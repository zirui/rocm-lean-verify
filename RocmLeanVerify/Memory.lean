import Std

/-! A byte reads-from relation shared by address spaces. `before` is an order
on *memory* events, not PC order and not a total hardware clock. Its edges
must be justified separately by the instruction/retirement model. -/
namespace RocmLeanVerify.Memory

inductive Space where | global | lds (workgroup : Nat) deriving DecidableEq, Repr
structure Access where
  space : Space
  addr : Nat
  wave : Nat
  lane : Fin 64
  event : Nat
  deriving DecidableEq

structure Write extends Access where
  bytes : List UInt8

def Write.byte (w : Write) (space : Space) (addr : Nat) : Option UInt8 := do
  guard (w.space = space ∧ w.addr ≤ addr)
  w.bytes[addr-w.addr]?

/-- Concurrent writers are not ordered just by their order in `writes`.
An ordered intervening overwrite prevents reading the earlier version. -/
inductive ReadsByte (before : Nat → Nat → Prop) (writes : List Write)
    (initial : Space → Nat → Option UInt8) (r : Access) (i : Nat) : UInt8 → Prop where
  | initial (backed : initial r.space (r.addr+i) = some b)
      (first : ∀ w ∈ writes, (w.byte r.space (r.addr+i)).isSome → ¬before w.event r.event) :
      ReadsByte before writes initial r i b
  | store (w : Write) (mem : w ∈ writes) (value : w.byte r.space (r.addr+i) = some b)
      (possible : ¬before r.event w.event)
      (latest : ∀ v ∈ writes, (v.byte r.space (r.addr+i)).isSome → before w.event v.event → ¬before v.event r.event) :
      ReadsByte before writes initial r i b

/-- A byte outside every modeled write retains its initial value, for any
execution order. An unbacked byte has no value witness. -/
theorem frame_byte (frame : ∀ w ∈ writes, w.byte r.space (r.addr+i) = none) :
    ReadsByte before writes initial r i v ↔ initial r.space (r.addr+i) = some v := by
  constructor
  · intro h; cases h with
    | initial eq _ => exact eq
    | store w mem eq _ _ => rw [frame w mem] at eq; contradiction
  · intro eq; apply ReadsByte.initial eq
    intro w hw; simp [frame w hw]

def wordByte (v : UInt32) (i : Nat) : UInt8 := .ofNat (v.toNat >>> (8*i))

def assemble (a b c d : UInt8) : UInt32 := .ofNat (a.toNat+256*(b.toNat+256*(c.toNat+256*d.toNat)))

def load32 (mem : Space → Nat → Option UInt8) (space : Space) (addr : Nat) : Option UInt32 := do
  return assemble (← mem space addr) (← mem space (addr+1)) (← mem space (addr+2)) (← mem space (addr+3))

theorem assemble_bytes (v : UInt32) : assemble (wordByte v 0) (wordByte v 1) (wordByte v 2) (wordByte v 3) = v := by
  apply UInt32.toNat_inj.mp
  simp [assemble,wordByte,Nat.shiftRight_eq_div_pow]; have := v.toNat_lt; omega

theorem byte_assemble (bytes : Fin 4 → UInt8) (k : Fin 4) :
    wordByte (assemble (bytes 0) (bytes 1) (bytes 2) (bytes 3)) k.val=bytes k := by
  apply UInt8.toNat_inj.mp
  have h0 := (bytes 0).toNat_lt; have h1 := (bytes 1).toNat_lt
  have h2 := (bytes 2).toNat_lt; have h3 := (bytes 3).toNat_lt
  have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases casesK with h|h|h|h <;> subst k <;> simp [wordByte,assemble,Nat.shiftRight_eq_div_pow,show (3 : Fin 4).val=3 by rfl] <;> omega

theorem load_backed (backed : ∀ k : Fin 4, mem sp (a+k.val) = some (wordByte v k.val)) : load32 mem sp a = some v := by
  unfold load32
  rw [show mem sp a = _ from backed 0, show mem sp (a+1) = _ from backed 1,
      show mem sp (a+2) = _ from backed 2, show mem sp (a+3) = _ from backed 3]
  exact congrArg some (assemble_bytes v)

def ReadsWord (before : Nat → Nat → Prop) (writes : List Write) (initial : Space → Nat → Option UInt8)
    (r : Access) (word : Fin 4 → UInt8) := ∀ i, ReadsByte before writes initial r i.val (word i)

/-- A backed immutable slice has exactly one possible value, and that value is
admitted. Writes elsewhere (including other workgroups' LDS) need not stop. -/
theorem immutable_word (before : Nat → Nat → Prop) (writes : List Write) (initial : Space → Nat → Option UInt8)
    (r : Access) (input result : Fin 4 → UInt8)
    (backed : ∀ i : Fin 4, initial r.space (r.addr+i.val) = some (input i))
    (frame : ∀ w ∈ writes, ∀ i : Fin 4, w.byte r.space (r.addr+i.val) = none) :
    ReadsWord before writes initial r result ↔ result = input := by
  constructor
  · intro h; funext i; cases h i with
    | initial b _ => exact Option.some.inj (b.symm.trans (backed i))
    | store w mem v _ _ => rw [frame w mem i] at v; contradiction
  · rintro rfl i; apply ReadsByte.initial (backed i)
    intro w hw; simp [frame w hw i]

/-- Quiescent byte after *all listed writes are visible*. If no write hits,
retain even an uninitialized initial byte. Otherwise any maximal overlapping
writer can supply it; list iteration order is not a visibility order. -/
inductive FinalByte (before : Nat → Nat → Prop) (writes : List Write) (space : Space)
    (addr : Nat) (initial : Option UInt8) : Option UInt8 → Prop where
  | initial (frame : ∀ w ∈ writes, w.byte space addr = none) : FinalByte before writes space addr initial initial
  | stored (w : Write) (mem : w ∈ writes) (hit : w.byte space addr = some b)
      (last : ∀ v ∈ writes, (v.byte space addr).isSome → ¬before w.event v.event) :
      FinalByte before writes space addr initial (some b)

theorem final_exists (irrefl : ∀ i, ¬before i i) (trans : ∀ i j k, before i j → before j k → before i k) :
    ∃ value, FinalByte before writes space addr initial value := by
  induction writes with
  | nil => exact ⟨_,.initial (by simp)⟩
  | cons u rest ih =>
    obtain ⟨_,obs⟩ := ih; cases obs with
    | initial empty =>
      cases hit : u.byte space addr with
      | none => exact ⟨_,.initial (by intro w hw; rcases List.mem_cons.mp hw with rfl|m; exact hit; exact empty _ m)⟩
      | some b =>
        refine ⟨_,.stored u (by simp) hit ?_⟩
        intro v hv present; rcases List.mem_cons.mp hv with rfl|m
        · exact irrefl _
        · simp [empty _ m] at present
    | stored w mem hit last =>
      by_cases newer : (u.byte space addr).isSome ∧ before w.event u.event
      · obtain ⟨b,ub⟩ := Option.isSome_iff_exists.mp newer.1
        refine ⟨_,.stored u (by simp) ub ?_⟩
        intro v hv present; rcases List.mem_cons.mp hv with rfl|m
        · exact irrefl _
        · exact fun e => last v m present (trans _ _ _ newer.2 e)
      · refine ⟨_,.stored w (by simp [mem]) hit ?_⟩
        intro v hv present; rcases List.mem_cons.mp hv with rfl|m
        · exact fun e => newer ⟨present,e⟩
        · exact last _ m present

/-- Final bytes are deterministic if any two writers of *different* values to
this byte are ordered. Equal payloads need not be ordered and disjoint stores
are irrelevant. This is a value result, not a proof of race freedom. -/
theorem final_unique (x : FinalByte before writes space addr initial a) (y : FinalByte before writes space addr initial b)
    (ordered : ∀ u ∈ writes, ∀ v ∈ writes, ∀ left right, u.byte space addr=some left → v.byte space addr=some right →
      left≠right → before u.event v.event ∨ before v.event u.event) : a=b := by
  cases x with
  | initial frame => cases y with
    | initial => rfl
    | stored w hw hit _ => rw [frame w hw] at hit; contradiction
  | stored u uh hit endU => cases y with
    | initial frame => rw [frame u uh] at hit; contradiction
    | stored v vh val endV =>
      congr 1; apply Decidable.byContradiction; intro ne
      rcases ordered u uh v vh _ _ hit val ne with edge|edge
      · exact endU v vh (by simp [val]) edge
      · exact endV u uh (by simp [hit]) edge

/-- Reading after every write has become visible is exactly a backed final
byte observation. Does not assume such a point at a barrier or partial wait. -/
theorem final_read (seen : ∀ w ∈ writes, before w.event r.event)
    (notFuture : ∀ w ∈ writes, ¬before r.event w.event) :
    ReadsByte before writes init r i b ↔ FinalByte before writes r.space (r.addr+i) (init r.space (r.addr+i)) (some b) := by
  constructor
  · intro obs; cases obs with
    | initial backed first =>
      rw [backed]; apply FinalByte.initial
      intro w mem; cases hit : w.byte r.space (r.addr+i) with
      | none => rfl
      | some v => exact False.elim (first w mem (by simp [hit]) (seen w mem))
    | store w mem hit _ latest =>
      exact .stored w mem hit (fun v hv present edge => latest v hv present edge (seen v hv))
  · intro obs; generalize h : init r.space (r.addr+i) = old at obs
    cases obs with
    | initial frame => exact .initial h (fun w hw hit => by simp [frame w hw] at hit)
    | stored w mem hit last => exact .store w mem hit (notFuture w mem) (fun v hv present edge => (last _ hv present edge).elim)

/-- A complete retirement of issued global (byte address, width) stores. For
frame proofs we intentionally allow *any* payloads and ordering; this cannot
exclude a faulty schedule by assuming SC. LDS writes are in another space. -/
def Completes (issued : List (Nat × Nat)) (history : List Write) :=
  ((history.filter (fun w => w.space == .global)).map (fun w => (w.addr,w.bytes.length))).Perm issued

theorem completes_exists (issued : List (Nat × Nat)) : ∃ history, Completes issued history := by
  let make := fun start (ps : List (Nat × Nat)) => (ps.zipIdx start).map fun (p,i) =>
    (⟨⟨.global,p.1,0,0,i⟩,List.replicate p.2 0⟩ : Write)
  suffices ∀ k, Completes issued (make k issued) from ⟨_,this 0⟩
  intro k; induction issued generalizing k with
  | nil => simp [Completes,make]
  | cons p ps ih => simpa [Completes,make] using List.Perm.cons p (ih (k+1))

private theorem complete_disjoint (retired : Completes issued history)
    (outside : ∀ p ∈ issued, address < p.1 ∨ p.1+p.2 ≤ address) :
    ∀ w ∈ history, w.byte .global address = none := by
  intro w hw
  by_cases same : w.space = .global
  · have member := retired.mem_iff.mp (List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,beq_iff_eq.mpr same⟩,rfl⟩)
    rcases outside _ member with low|high
    · simp [Write.byte,guard,same,show ¬w.addr≤address by omega]
    · have end_ : w.bytes.length ≤ address-w.addr := by omega
      by_cases lo : w.addr ≤ address <;> simp [Write.byte,guard,same,lo,List.getElem?_eq_none end_]
  · simp [Write.byte,guard,same]

/-- Exact byte preservation outside the footprint at a read or at quiescence. -/
theorem complete_frame (retired : Completes issued history)
    (outside : ∀ p ∈ issued, address < p.1 ∨ p.1+p.2 ≤ address) :
    ReadsByte before history init ⟨.global,address,wave,lane,stamp⟩ 0 v ↔ init .global address = some v :=
  frame_byte (complete_disjoint retired outside)

theorem complete_final_frame (retired : Completes issued history)
    (outside : ∀ p ∈ issued, address < p.1 ∨ p.1+p.2 ≤ address) :
    FinalByte before history .global address initial v ↔ v = initial := by
  have untouched := complete_disjoint retired outside
  constructor
  · intro obs; cases obs with
    | initial => rfl
    | stored w hw hit _ => rw [untouched w hw] at hit; contradiction
  · rintro rfl; exact .initial untouched

end RocmLeanVerify.Memory
