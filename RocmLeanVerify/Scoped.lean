import RocmLeanVerify.Memory

/-! Aligned word atomics, one dispatch. Cache-policy bits alone do not create
an acquire/release edge. `publishes`/`acquires` describe validated sequences
or source-level obligations, not a property of every device-scope access. -/
namespace RocmLeanVerify.Scoped

inductive Thread where
  | gpu (device group wave : Nat) (lane : Fin 64)
  | host (threadId : Nat)
  deriving DecidableEq
inductive Scope where | wave | group | device | system deriving DecidableEq

def Scope.includes (s : Scope) (a b : Thread) := match s,a,b with
  | .system,_,_ => true
  | .device,.gpu d ..,.gpu d' .. => d==d'
  | .group,.gpu d g ..,.gpu d' g' .. => d==d' && g==g'
  | .wave,.gpu d g w _,.gpu d' g' w' _ => d==d' && g==g' && w==w'
  | _,_,_ => false

/-- Logical byte ranges, already translated to allocation addresses in one
agent. LDS identity includes its workgroup. `none` denotes an ordinary access. -/
structure AccessRange where
  thread : Thread
  space : Memory.Space
  addr : Nat
  bytes : Nat
  write : Bool
  atomic : Option Scope := none

def AccessRange.overlaps (a b : AccessRange) := a.space=b.space ∧ a.bytes>0 ∧ b.bytes>0 ∧
  a.addr < b.addr+b.bytes ∧ b.addr < a.addr+a.bytes

def AccessRange.coAtomic (a b : AccessRange) : Bool := Id.run do
  let some s := a.atomic | return false
  let some t := b.atomic | return false
  return a.addr==b.addr && a.bytes==b.bytes && a.bytes>0 && a.addr%a.bytes==0 &&
    s.includes a.thread b.thread && t.includes b.thread a.thread

/-- Race-freedom obligation, not a rule assigning a value to a racy HIP
program. Mixed-width/partially overlapping atomics are not certified here. -/
def Conflict (a b : AccessRange) := a.thread ≠ b.thread ∧ a.overlaps b ∧ (a.write || b.write) = true

def UnorderedConflict (range : ι → AccessRange) (before : ι → ι → Prop) (i j : ι) :=
  Conflict (range i) (range j) ∧ ¬before i j ∧ ¬before j i ∧ !(range i).coAtomic (range j)

theorem overlap_byte (a b : AccessRange) : a.overlaps b ↔ a.space = b.space ∧
    ∃ k, a.addr ≤ k ∧ k < a.addr+a.bytes ∧ b.addr ≤ k ∧ k < b.addr+b.bytes := by
  unfold AccessRange.overlaps
  constructor
  · rintro ⟨space,p,q,left,right⟩; exact ⟨space,max a.addr b.addr,by omega,by omega,by omega,by omega⟩
  · rintro ⟨space,k,ka,kb,kc,kd⟩; exact ⟨space,by omega,by omega,by omega,by omega⟩

structure Atomic where
  thread : Thread
  scope : Scope
  addr : Nat
  seqNo : Nat -- program order in thread
  publishes : Bool := false
  acquires : Bool := false

inductive HB (op : ι → Atomic) (origin : ι → ι → Prop) : ι → ι → Prop where
  | po : (op i).thread = (op j).thread → (op i).seqNo < (op j).seqNo → HB op origin i j
  | sync : origin i j → (op i).addr = (op j).addr → (op i).publishes → (op j).acquires →
      (op i).scope.includes (op i).thread (op j).thread →
      (op j).scope.includes (op j).thread (op i).thread → HB op origin i j
  | trans : HB op origin i j → HB op origin j k → HB op origin i k

abbrev Direct (op : ι → Atomic) (rf : ι → Option ι) := HB op (fun i j => rf j = some i)

theorem HB.cover {op : ι → Atomic} {origin : ι → ι → Prop} (r : ι → ι → Prop)
    (po : ∀ i j, (op i).thread=(op j).thread → (op i).seqNo < (op j).seqNo → r i j)
    (sw : ∀ i j, origin i j → (op i).addr=(op j).addr → (op i).publishes → (op j).acquires →
      (op i).scope.includes (op i).thread (op j).thread → (op j).scope.includes (op j).thread (op i).thread → r i j)
    (transitive : ∀ i j k, r i j → r j k → r i k) (edge : HB op origin i j) : r i j := by
  induction edge with
  | po p q => exact po _ _ p q
  | sync f a p q w v => exact sw _ _ f a p q w v
  | trans _ _ ih jh => exact transitive _ _ _ ih jh

-- A write of the same numerical flag from a different publisher is not sufficient.
theorem message (op : Nat → Atomic) (rf : Nat → Option Nat) (w : Memory.Write) (r : Memory.Access)
    (flagW flagR : Nat) (published : Direct op rf w.event flagW) (observed : Direct op rf flagR r.event)
    (readFrom : rf flagR = some flagW) (same : (op flagW).addr = (op flagR).addr)
    (rel : (op flagW).publishes) (acq : (op flagR).acquires)
    (ws : (op flagW).scope.includes (op flagW).thread (op flagR).thread)
    (rs : (op flagR).scope.includes (op flagR).thread (op flagW).thread)
    (payload : w.byte r.space (r.addr+i) = some b) :
    Memory.ReadsByte (Direct op rf) [w] init r i value → value = b := by
  intro h; cases h with
  | initial _ first =>
    have seen := first w (by simp) (by simp [payload])
    exact False.elim (seen (.trans published (.trans (.sync readFrom same rel acq ws rs) observed)))
  | store s mem val _ _ => simp only [List.mem_singleton] at mem; subst s; exact Option.some.inj (val.symm.trans payload)

theorem no_acquire_edge (op : ι → Atomic) (origin : ι → ι → Prop)
    (absent : ∀ j, (op j).acquires = false) (h : HB op origin i j) : (op i).thread = (op j).thread := by
  induction h with
  | po eq _ => exact eq
  | sync _ _ _ acq _ _ => simp [absent] at acq
  | trans _ _ ih jh => exact ih.trans jh

inductive WordOp where | ordinary | load | store (v : UInt32) | add (delta : UInt32)
  deriving DecidableEq

def WordOp.atomic : WordOp → Bool | .ordinary => false | _ => true
def WordOp.writes : WordOp → Bool | .load | .ordinary => false | _ => true
def WordOp.reads : WordOp → Bool | .store _ | .ordinary => false | _ => true

theorem WordOp.atomic_of_writes (op : WordOp) (h : op.writes) : op.atomic := by cases op <;> simp_all [writes,atomic]
theorem WordOp.atomic_of_reads (op : WordOp) (h : op.reads) : op.atomic := by cases op <;> simp_all [reads,atomic]

def WordOp.apply (old : UInt32) : WordOp → UInt32
  | .load | .ordinary => old | .store v => v | .add d => old+d

/-- Per-address modification order and the number of writes observed before each
operation. Coherence is per word, not one SC interleaving of all addresses. -/
structure History (ι : Type) where
  order : Nat → List ι
  cut : ι → Nat

def History.source (h : History ι) (op : ι → Atomic) (i : ι) : Option ι :=
  ((h.order (op i).addr).take (h.cut i)).getLast?

def History.preValue (h : History ι) (op : ι → Atomic) (kind : ι → WordOp)
    (init : Nat → UInt32) (i : ι) : UInt32 :=
  ((h.order (op i).addr).take (h.cut i)).foldl (fun v j => (kind j).apply v) (init (op i).addr)

/-- C++20 release sequence restricted to the supported aligned-word RMWs:
the reader's observed prefix ends at the head or at a contiguous chain of
RMWs after it. Compare IDs, not just the observed numerical flag value. -/
def History.head [DecidableEq ι] (h : History ι) (op : ι → Atomic) (kind : ι → WordOp) (i j : ι) : Bool :=
  let mo := h.order (op j).addr
  h.cut i < h.cut j && mo[h.cut i]? == some i &&
    ((mo.take (h.cut j)).drop (h.cut i+1)).all (fun e => (kind e).reads && (kind e).writes)

abbrev History.before [DecidableEq ι] (h : History ι) (op : ι → Atomic) (kind : ι → WordOp) :=
  HB op (fun i j => h.head op kind i j = true)

/-- Aligned atomics with fixed operands, no mixed-size aliasing. Cross-agent
word identity/coherence requires explicitly fine-grained shared backing and
system scope on both sides. Never infer shared backing from equal addresses. -/
structure Admitted [DecidableEq ι] (op : ι → Atomic) (kind : ι → WordOp) (h : History ι)
    (systemWord : Nat → Bool := fun _ => false) : Prop where
  aligned : ∀ i, (kind i).atomic → (op i).addr%4=0
  participants : ∀ i j, (op i).addr=(op j).addr → ((kind i).atomic && (kind j).atomic && ((kind i).writes || (kind j).writes)) →
    (Scope.device.includes (op i).thread (op j).thread ∨
      (systemWord (op i).addr ∧ (op i).scope = .system ∧ (op j).scope = .system)) ∧
    (op i).scope.includes (op i).thread (op j).thread
  orderTypes : ∀ i, ((op i).publishes → (kind i).writes) ∧ ((op i).acquires → (kind i).reads)
  distinct : ∀ addr, (h.order addr).Nodup
  members : ∀ i addr, i ∈ h.order addr ↔ (op i).addr=addr ∧ (kind i).writes
  validCut : ∀ i, h.cut i ≤ (h.order (op i).addr).length
  modify : ∀ i, (kind i).writes → (h.order (op i).addr)[h.cut i]? = some i
  acyclic : ∀ i, ¬h.before op kind i i
  coherent : ∀ i j, h.before op kind i j → (op i).addr=(op j).addr → (kind i).atomic → (kind j).atomic →
    h.cut i + (kind i).writes.toNat ≤ h.cut j

/-- No other writer can intervene between an RMW's source and its modification. -/
theorem add_observes_predecessor [DecidableEq ι] {op : ι → Atomic} {kind : ι → WordOp} {h : History ι}
    (ok : Admitted op kind h backing) (init : Nat → UInt32) (add : kind i = .add n) :
    (h.order (op i).addr)[h.cut i]? = some i ∧
    ((h.order (op i).addr).take (h.cut i + 1)).foldl (fun v j => (kind j).apply v) (init (op i).addr) =
      h.preValue op kind init i + n := by
  have pos := ok.modify i (by simp [add,WordOp.writes])
  refine ⟨pos,?_⟩
  obtain ⟨bound,entry⟩ := List.getElem?_eq_some_iff.mp pos
  rw [List.take_succ_eq_append_getElem bound]; simp [entry,add,History.preValue,WordOp.apply]

end RocmLeanVerify.Scoped
