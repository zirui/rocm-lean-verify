import RocmLeanVerify.Scoped

/-! Aligned coherent atomic words refine byte reads-from. The converse is
not valid: independent byte witnesses alone do not exclude tearing. -/
namespace RocmLeanVerify.Scoped
open Memory

def site (op : Fin n → Atomic) (i : Fin n) : Access :=
  match (op i).thread with
  | .gpu _ _ w l => ⟨.global,(op i).addr,w,l,i.val⟩
  | .host _ => ⟨.global,(op i).addr,0,0,i.val⟩
def wordWrite (op : Fin n → Atomic) (kind : Fin n → WordOp) (h : History (Fin n))
    (init : Nat → UInt32) (i : Fin n) : Write :=
  let v := (kind i).apply (h.preValue op kind init i)
  ⟨site op i,List.ofFn fun k : Fin 4 => wordByte v k.val⟩
def hbN (op : Fin n → Atomic) (kind : Fin n → WordOp) (h : History (Fin n)) (a b : Nat) :=
  ∃ i j, i.val=a ∧ j.val=b ∧ h.before op kind i j

private theorem site_event (op : Fin n → Atomic) (i) : (site op i).event=i.val := by unfold site; split <;> rfl
private theorem site_addr (op : Fin n → Atomic) (i) : (site op i).addr=(op i).addr := by unfold site; split <;> rfl
private theorem site_space (op : Fin n → Atomic) (i) : (site op i).space=.global := by unfold site; split <;> rfl
private theorem hbN_at {op : Fin n → Atomic} {kind h} {a b : Fin n} :
    hbN op kind h a.val b.val ↔ h.before op kind a b := by
  constructor
  · rintro ⟨i,j,hi,hj,edge⟩; exact Fin.ext hi ▸ Fin.ext hj ▸ edge
  · exact fun edge => ⟨a,b,rfl,rfl,edge⟩

private theorem byte_written (op : Fin n → Atomic) (kind h init) (i : Fin n) (k : Fin 4) :
    (wordWrite op kind h init i).byte .global ((op i).addr+k.val) =
      some (wordByte ((kind i).apply (h.preValue op kind init i)) k.val) := by
  have choices : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases choices with hk|hk|hk|hk <;> subst k <;> simp [Write.byte,wordWrite,site_space,site_addr,guard] <;> rfl

/-- All bytes come from the same source ID, not four independently selected stores. -/
theorem source_value {op : Fin n → Atomic} {kind h} (ok : Admitted op kind h backing) (init : Nat → UInt32)
    (j : Fin n) : match h.source op j with
    | none => h.cut j=0 ∧ h.preValue op kind init j = init (op j).addr
    | some i => (op i).addr = (op j).addr ∧ (kind i).writes ∧ h.cut j = h.cut i+1 ∧
        h.preValue op kind init j = (kind i).apply (h.preValue op kind init i) := by
  cases cut : h.cut j with
  | zero => simp [History.source,History.preValue,cut]
  | succ t =>
    have lim := ok.validCut j
    have inside : t < (h.order (op j).addr).length := by omega
    let i := (h.order (op j).addr)[t]
    have hi : i ∈ h.order (op j).addr := List.getElem_mem ..
    obtain ⟨addr,wr⟩ := (ok.members i _).mp hi
    have pos := ok.modify i wr; rw [addr] at pos
    have idx : t = h.cut i := List.getElem?_inj inside (ok.distinct _) ((List.getElem?_eq_getElem inside).trans pos.symm)
    have rf : h.source op j = some i := by rw [History.source,cut,List.take_succ_eq_append_getElem inside,List.getLast?_concat]
    rw [rf]; refine ⟨addr,wr,by omega,?_⟩
    simp only [History.preValue,cut,addr,←idx,List.take_succ_eq_append_getElem inside,List.foldl_append,List.foldl_cons,List.foldl_nil,i]

/-- Reading a release directly is the zero-intermediate-RMW case of a release
sequence; matching the numerical flag value alone would not suffice. -/
theorem direct_head {op : Fin n → Atomic} {kind h} (ok : Admitted op kind h backing)
    (rf : h.source op j = some i) : h.head op kind i j = true := by
  have facts := source_value ok (fun _ => 0) j
  simp only [rf] at facts; obtain ⟨addr,wr,cut,_⟩ := facts
  have pos := ok.modify i wr; rw [addr] at pos
  simp [History.head,cut,pos]

/-- An atomic load or RMW's pre-op value has a legal ordinary byte projection
for every admitted history, including the backed initial word at cut zero. -/
theorem preValue_bytes {op : Fin n → Atomic} {kind h} (ok : Admitted op kind h backing)
    (init : Nat → UInt32) (mem : Space → Nat → Option UInt8) (j : Fin n) (reads : (kind j).reads)
    (backed : ∀ k : Fin 4, mem .global ((op j).addr+k.val) = some (wordByte (init (op j).addr) k.val)) :
    ReadsWord (hbN op kind h) ((h.order (op j).addr).map (wordWrite op kind h init)) mem (site op j)
      (fun k => wordByte (h.preValue op kind init j) k.val) := by
  intro k; have facts := source_value ok init j
  cases rf : h.source op j with
  | none =>
    simp only [rf] at facts; obtain ⟨cut,v⟩ := facts
    apply ReadsByte.initial
    · simpa [site_space,site_addr,v] using backed k
    · intro _ member _ edge; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
      obtain ⟨addr,wr⟩ := (ok.members ..).mp hi
      have e := ok.coherent i j (hbN_at.mp (by simpa [wordWrite,site_event] using edge)) addr ((kind i).atomic_of_writes wr) ((kind j).atomic_of_reads reads)
      simp [wr,cut] at e
  | some i =>
    simp only [rf] at facts; obtain ⟨addr,wr,cut,v⟩ := facts
    have hi := (ok.members i _).mpr ⟨addr,wr⟩
    apply ReadsByte.store (wordWrite op kind h init i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    · simpa only [addr,site_addr,site_space,v] using byte_written op kind h init i k
    · intro edge; have := ok.coherent j i (hbN_at.mp (by simpa [wordWrite,site_event] using edge)) addr.symm ((kind j).atomic_of_reads reads) ((kind i).atomic_of_writes wr); omega
    · intro _ member _ left right; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp member
      obtain ⟨ua,uw⟩ := (ok.members ..).mp hu
      have l := ok.coherent i u (hbN_at.mp (by simpa [wordWrite,site_event] using left)) (addr.trans ua.symm) ((kind i).atomic_of_writes wr) ((kind u).atomic_of_writes uw)
      have r := ok.coherent u j (hbN_at.mp (by simpa [wordWrite,site_event] using right)) ua ((kind u).atomic_of_writes uw) ((kind j).atomic_of_reads reads)
      simp only [wr,uw,Bool.toNat_true] at l r; omega

/-- Atomic final observation uses modification order at this address, not a
single global clock or just happens-before. Every byte is from the last RMW
or store, or from the initial word when the modification order is empty. -/
def History.finalValue (h : History ι) (kind : ι → WordOp) (init : Nat → UInt32) (addr : Nat) :=
  (h.order addr).foldl (fun v i => (kind i).apply v) (init addr)

def moStamp (h : History (Fin n)) (id : Nat) := if ok : id<n then h.cut ⟨id,ok⟩ else 0

theorem finalValue_bytes {op : Fin n → Atomic} {kind h} (ok : Admitted op kind h backing)
    (init : Nat → UInt32) (a : Nat) (k : Fin 4) :
    FinalByte (fun i j => moStamp h i < moStamp h j) ((h.order a).map (wordWrite op kind h init))
      .global (a+k.val) (some (wordByte (init a) k.val)) v ↔ v=some (wordByte (h.finalValue kind init a) k.val) := by
  let ws := (h.order a).map (wordWrite op kind h init)
  have atPos (i : Fin n) (mem : i ∈ h.order a) : (h.order a)[h.cut i]? = some i := by
    obtain ⟨eq,wr⟩ := (ok.members i a).mp mem; simpa only [eq] using ok.modify i wr
  have ordered (u : Write) (hu : u ∈ ws) (t : Write) (ht : t ∈ ws) (left right : UInt8)
      (one : u.byte .global (a+k.val)=some left) (two : t.byte .global (a+k.val)=some right) (ne : left≠right) :
      moStamp h u.event < moStamp h t.event ∨ moStamp h t.event < moStamp h u.event := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    simp only [wordWrite,site_event,moStamp,Fin.isLt,dif_pos]
    change h.cut i<h.cut j ∨ h.cut j<h.cut i
    by_cases eq : h.cut i=h.cut j
    · have same : i=j := Option.some.inj ((atPos i hi).symm.trans (eq ▸ atPos j hj))
      subst j; exact False.elim (ne (Option.some.inj (one.symm.trans two)))
    · omega
  suffices final : FinalByte (fun i j => moStamp h i < moStamp h j) ws .global (a+k.val)
      (some (wordByte (init a) k.val)) (some (wordByte (h.finalValue kind init a) k.val)) from
    ⟨fun obs => final_unique obs final ordered,fun eq => eq ▸ final⟩
  rcases List.eq_nil_or_concat (h.order a) with empty|⟨pre,last,tail⟩
  · simp [ws,History.finalValue,empty]; apply FinalByte.initial; simp
  · rw [List.concat_eq_append] at tail
    have hl : last ∈ h.order a := by simp [tail]
    have addr := ((ok.members last a).mp hl).1
    have lastPos : (h.order a)[pre.length]? = some last := by simp [tail]
    have cut := List.getElem?_inj (by simp [tail] : pre.length < (h.order a).length) (ok.distinct a) (lastPos.trans (atPos last hl).symm)
    apply FinalByte.stored (wordWrite op kind h init last) (List.mem_map.mpr ⟨last,hl,rfl⟩)
    · have val : h.finalValue kind init a = (kind last).apply (h.preValue op kind init last) := by
        simp [History.finalValue,History.preValue,addr,tail,←cut]
      simpa only [addr,val] using byte_written op kind h init last k
    · intro w hw _; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      have idx := (List.getElem?_eq_some_iff.mp (atPos j hj)).1; rw [tail,List.length_append] at idx
      simp only [wordWrite,site_event,moStamp,Fin.isLt,dif_pos]; change ¬h.cut last<h.cut j
      change h.cut j < pre.length+1 at idx; omega

#print axioms finalValue_bytes
#print axioms source_value
#print axioms preValue_bytes
end RocmLeanVerify.Scoped
