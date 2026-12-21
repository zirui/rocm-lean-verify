import RocmLeanVerify.Mixed

namespace MixedLitmus
open RocmLeanVerify Scoped Memory Mixed

-- Producer's payload and consumer's payload read are ordinary bytes; only
-- flag is atomic. Test a successful poll, not an implicit device-wide fence.
private def p (sync : Bool) (i : Fin 4) : Mixed.Event :=
  let a : Atomic := ⟨.gpu 0 (if i.val<2 then 0 else 1) 0 0,.device,if i==1 || i==2 then 4 else 0,
                      i.val,sync && i==1,sync && i==2⟩
  ⟨a,.global,if i==0 then .write [77] else if i==1 then .word (.store 1) else if i==2 then .word .load else .read 1⟩
private def hist : History (Fin 4) := ⟨fun a => if a==4 then [1] else [],fun i => if i==2 then 1 else 0⟩
private def mem (_ : Space) (_ : Nat) : Option UInt8 := some 0
private def init (_ : Nat) : UInt32 := 0
private def run (fresh : Bool) : Run 4 := ⟨hist,fun i k =>
  if i==2 then some (wordByte 1 k) else if i==3 && fresh then some 77 else some 0⟩
private def P (s f : Bool) := Allowed (p s) (run f) mem init (fun _ => false)
private def cover (s : Bool) (i j : Fin 4) := i.val<j.val && (s || (p s i).thread==(p s j).thread)

private theorem hb {i j : Fin 4} (e : hist.before (ops (p s)) (kinds (p s)) i j) : cover s i j := by
  apply HB.cover (fun i j => cover s i j = true) _ _ _ e <;> cases s <;> decide +kernel

private theorem coherent (s : Bool) : Scoped.Admitted (ops (p s)) (kinds (p s)) hist (fun _ => false) := by
  constructor
  · cases s <;> decide
  · cases s <;> decide
  · cases s <;> decide
  · intro a; by_cases eq : a=4 <;> simp [hist,eq]
  · intro i a; by_cases eq : a=4
    · subst a; exact (by decide : ∀ s i, i ∈ hist.order 4 ↔ ((p s i).addr=4 ∧ (kinds (p s) i).writes)) s i
    · have addr := (by decide : ∀ s i, (kinds (p s) i).writes → (p s i).addr=4) s i
      simp [hist,eq]; intro same
      cases wr : (kinds (p s) i).writes with
      | false => rfl
      | true => exact False.elim (eq (same ▸ addr wr))
  · cases s <;> decide
  · cases s <;> decide
  · intro i e; have := hb e; simp [cover] at this
  · intro i j e same ai aj
    exact (by decide +kernel : ∀ s i j, cover s i j → (p s i).addr=(p s j).addr → (kinds (p s) i).atomic →
      (kinds (p s) j).atomic → hist.cut i + (kinds (p s) i).writes.toNat ≤ hist.cut j) s i j (hb e) same ai aj

private def payload (s : Bool) : Write := ⟨accessed (p s) 0,[77]⟩
private def flag (s : Bool) := wordWrite (ops (p s)) (kinds (p s)) hist init 1
private theorem ws (s : Bool) : stores (p s) hist init = [payload s,flag s] := by cases s <;> rfl
private theorem recordTime (e : hbN (ops (p s)) (kinds (p s)) hist a b) : a<b ∧ (s=false → (a<2 ↔ b<2)) := by
  obtain ⟨i,j,rfl,rfl,edge⟩ := e
  exact (by decide : ∀ s i j, cover s i j → i.val<j.val ∧ (s=false → (i.val<2 ↔ j.val<2))) s i j (hb edge)

private theorem allowed (s fresh : Bool) (ok : s → fresh) : P s fresh := by
  constructor
  · exact coherent s
  · intro i k eq; have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases choices with h|h|h|h <;> subst i <;> cases s <;> cases eq <;> decide
  · intro i j data ki eq
    have test : ∀ s i, (kinds (p s) i).atomic → ¬(p s i).range.overlaps (p s 0).range := by
      unfold AccessRange.overlaps; decide
    have only : j=0 := by
      cases h : j.val with
      | zero => exact Fin.ext h
      | succ n => have : j=1 ∨ j=2 ∨ j=3 := by omega
                  rcases this with h|h|h <;> subst j <;> cases eq
    subst j; exact test s i ki
  · intro i reads k; have := (by decide : ∀ s i, (kinds (p s) i).reads → i=2) s i reads
    subst i; cases s <;> cases fresh <;> rfl
  · intro i width eq j lt; have only : i=3 := by
      by_cases h : i=3; exact h
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases this with hi|hi|hi <;> subst i <;> cases eq
    subst i; have one : width=1 := by cases eq; rfl
    have zero : j=0 := by omega
    subst j
    cases fresh with
    | true =>
      change ReadsByte _ (stores (p s) hist init) mem _ 0 (77 : UInt8); rw [ws]
      apply ReadsByte.store (payload s) (by simp) rfl
      · intro edge; have bad : 3<0 := (recordTime edge).1; omega
      · intro v member byte edge; rcases List.mem_cons.mp member with h|h
        · subst v; have bad : 0<0 := (recordTime edge).1; omega
        · simp only [List.mem_singleton] at h; subst v; cases s <;> contradiction
    | false =>
      change ReadsByte _ (stores (p s) hist init) mem _ 0 (0 : UInt8); rw [ws]
      have off : s=false := by cases s <;> simp_all
      subst s; apply ReadsByte.initial rfl; intro v member present edge
      rcases List.mem_cons.mp member with h|h
      · subst v; have bad := (recordTime edge).2 rfl; exact (by decide : ¬((0:Nat)<2 ↔ 3<2)) bad
      · simp only [List.mem_singleton] at h; subst v; contradiction

-- A relaxed stale observation has a witness but is a data race, unlike the
-- all-atomic relaxed control. Release/acquire orders the byte, not just the flag.
theorem stale_fault : P false false ∧ Fault (p false) (run false) (fun _ _ => true) (fun _ => false) := by
  refine ⟨allowed false false id,Or.inr (Or.inr (Or.inr (Or.inl ⟨0,3,?_,?_,?_,?_⟩)))⟩
  · unfold Conflict AccessRange.overlaps; decide
  · intro e; have := hb e; contradiction
  · intro e; have := hb e; contradiction
  · decide

theorem synchronized : P true true ∧ ¬P true false := by
  refine ⟨allowed true true id,?_⟩
  intro bad
  have sw : hist.before (ops (p true)) (kinds (p true)) 1 2 := .sync rfl rfl rfl rfl rfl rfl
  have order : hist.before (ops (p true)) (kinds (p true)) 0 3 :=
    .trans (.po (j:=1) rfl (by decide)) (.trans sw (.po (i:=2) rfl (by decide)))
  have read := bad.byteRead 3 1 rfl 0 (by decide)
  change ReadsByte _ (stores (p true) hist init) mem _ 0 (0:UInt8) at read
  rw [ws] at read; cases read with
  | initial _ first => exact first (payload true) (by simp) rfl ⟨0,3,rfl,rfl,order⟩
  | store w member value _ _ => rcases List.mem_cons.mp member with h|h
                                · subst w; contradiction
                                · simp only [List.mem_singleton] at h; subst w; contradiction
-- Unlike enumerating the two witnesses, this conclusion holds for *any*
-- admitted history that reads the release, with any otherwise legal read observations.
theorem publication (ok : Allowed (p true) z mem init (fun _ => false))
    (rf : z.history.source (ops (p true)) 2 = some 1) : z.result 3 0 = some 77 ∧
    ¬UnorderedConflict (fun i => (p true i).range) (z.history.before (ops (p true)) (kinds (p true))) 0 3 := by
  have sync : z.history.before (ops (p true)) (kinds (p true)) 1 2 :=
    .sync (direct_head ok.wordHistory rf) rfl rfl rfl rfl rfl
  have edge : z.history.before (ops (p true)) (kinds (p true)) 0 3 :=
    .trans (.po (j:=1) rfl (by decide)) (.trans sync (.po (i:=2) rfl (by decide)))
  refine ⟨?_,fun race => race.2.1 edge⟩
  have read := ok.byteRead 3 1 rfl 0 (by decide)
  cases res : z.result 3 0 with
  | none => simp only [res] at read; have := read.1; contradiction
  | some b =>
    simp only [res] at read
    change ReadsByte _ [payload true,flag true] _ _ _ b at read
    cases read with
    | initial _ first => exact False.elim (first (payload true) (by simp) rfl ⟨0,3,rfl,rfl,edge⟩)
    | store w member value _ _ => rcases List.mem_cons.mp member with h|h
                                  · subst w; exact value.symm
                                  · simp only [List.mem_singleton] at h; subst w; contradiction

#print axioms publication
#print axioms stale_fault
#print axioms synchronized
end MixedLitmus
