import RocmLeanVerify.Gfx950
import Lean.Elab.Tactic.Omega

namespace RocmLeanVerify

/-- Relative to an aligned allocation base. Width and alignment need not coincide. -/
abbrev Legal (extent width alignment start : Nat) : Prop :=
  0 < width ∧ 0 < alignment ∧ start % alignment = 0 ∧ start + width ≤ extent

abbrev Owned {P : Nat} (extent width alignment : Nat) (write : Fin P → Nat) : Prop :=
  (0 < width ∧ 0 < alignment) ∧ (∀ p, Legal extent width alignment (write p)) ∧
  ∀ p q, p ≠ q → write p + width ≤ write q ∨ write q + width ≤ write p

theorem byte_owner {write : Fin P → Nat} (h : Owned extent width alignment write)
    (p q : Fin P) (b : Nat) (hp : write p ≤ b ∧ b < write p + width)
    (hq : write q ≤ b ∧ b < write q + width) : p = q := by
  by_cases eq : p = q
  · exact eq
  · have sep := h.2.2 p q eq; omega

/-- Symbolic payloads describe the whole vector, not just its storage address. -/
abbrev Storage {α : Type u} {P R : Nat} (extent width alignment : Nat)
    (write : Fin P → Nat) (read : Fin R → Nat) (produced : Fin P → α) (expected : Fin R → α) :=
  Owned extent width alignment write ∧ ∀ r, ∃ p, read r = write p ∧ expected r = produced p

theorem storage_read_bounds {write : Fin P → Nat} {read : Fin R → Nat}
    {produced : Fin P → α} {expected : Fin R → α}
    (h : Storage extent width alignment write read produced expected) (r : Fin R) :
    Legal extent width alignment (read r) := by
  obtain ⟨p, eq, _⟩ := h.2 r
  rw [eq]; exact h.1.2.1 p

theorem producer_payload {write : Fin P → Nat} {read : Fin R → Nat}
    {produced : Fin P → α} {expected : Fin R → α}
    (h : Storage extent width alignment write read produced expected)
    (p : Fin P) (r : Fin R) (eq : read r = write p) : produced p = expected r := by
  obtain ⟨q, atRead, payload⟩ := h.2 r
  have same : write p = write q := eq.symm.trans atRead
  have pos := h.1.1.1
  have member : write p ≤ write p ∧ write p < write p + width := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right pos⟩
  have owner : p = q := byte_owner h.1 p q (write p) member (by simpa only [same] using member)
  exact owner ▸ payload.symm

/-- One uniform, completed workgroup trace. Each issue and zero wait names a counter class. -/
inductive Event (κ : Type) where
  | issue (counter : κ) | waitZero (counter : κ) | barrier | other
  deriving DecidableEq

def Drains : Option (Event κ) → Event κ → Prop
  | some (.issue a), .waitZero b => a = b
  | _, _ => False
instance [DecidableEq κ] (a : Option (Event κ)) (b : Event κ) : Decidable (Drains a b) := by
  cases a with
  | none => cases b <;> exact isFalse id
  | some a => cases a <;> cases b <;> simp only [Drains] <;> infer_instance

abbrev Ready (s : List (Event κ)) (p u : Nat) :=
  u < s.length ∧ ∃ i : Fin s.length, p < i.val ∧ i.val < u ∧ Drains s[p]? s[i]

abbrev Published (s : List (Event κ)) (p u : Nat) :=
  u < s.length ∧ ∃ b : Fin s.length, s[b] = .barrier ∧ b.val < u ∧ Ready s p b.val

structure Execution (Wave : Type) (s : List (Event κ)) where
  issue : Wave → Nat → Nat
  ret : Wave → Nat → Nat
  complete : Wave → Nat → Nat
  issue_return : ∀ w i, i < s.length → issue w i ≤ ret w i
  issue_complete : ∀ w p c, s[p]? = some (.issue c) → issue w p ≤ complete w p
  in_wave : ∀ w i j, i < j → j < s.length → ret w i < issue w j
  zero : ∀ w p (i : Fin s.length), p < i.val → Drains s[p]? s[i] → complete w p ≤ ret w i
  rendezvous : ∀ w v (b : Fin s.length), s[b] = .barrier → issue w b ≤ ret v b

theorem ready_before_consume (e : Execution Wave s) (h : Ready s p u) (w : Wave) :
    e.complete w p < e.issue w u := by
  obtain ⟨hu, i, hpi, hiu, hd⟩ := h
  exact Nat.lt_of_le_of_lt (e.zero w p i hpi hd) (e.in_wave w i u hiu hu)

theorem published_before_consume (e : Execution Wave s) (h : Published s p u) (w v : Wave) :
    e.complete w p < e.issue v u := by
  obtain ⟨hu, b, hb, hbu, hr⟩ := h
  exact Nat.lt_trans (Nat.lt_of_lt_of_le (ready_before_consume e hr w) (e.rendezvous w v b hb))
    (e.in_wave v b u hbu hu)

/-- Consistency witness, not a timing model of any GPU. -/
def lockstep (Wave : Type) (s : List (Event κ)) : Execution Wave s where
  issue := fun _ i => 3*i
  ret := fun _ i => 3*i+2
  complete := fun _ i => 3*i+1
  issue_return := by intros; omega
  issue_complete := by intros; omega
  in_wave := by intros; omega
  zero := by intros; omega
  rendezvous := by intros; omega

end RocmLeanVerify
