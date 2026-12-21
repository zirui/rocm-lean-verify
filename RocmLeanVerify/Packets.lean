import RocmLeanVerify

namespace RocmLeanVerify

/-- Packet stores retire in any order. Unwritten addresses keep their old value. -/
def scatter (addr : ι → Nat) (value : ι → α) (old : Nat → α) : List ι → Nat → α
  | [], a => old a
  | i :: rest, a => if addr i = a then value i else scatter addr value old rest a

theorem scatter_read {put : Fin P → Nat} {get : Fin R → Nat}
    (h : Storage extent width align put get src spec)
    (input : Nat → α) (old : Nat → α) (order : List (Fin P)) (full : ∀ i, i ∈ order)
    (r : Fin R) :
    scatter put (fun i => input (src i)) old order (get r) = input (spec r) := by
  obtain ⟨w, addr, _⟩ := h.2 r
  have mem := full w
  clear full
  induction order with
  | nil => simp at mem
  | cons i rest ih =>
    by_cases eq : put i = get r
    · simp [scatter, eq, producer_payload h i r eq.symm]
    · have ne : w ≠ i := by intro e; subst i; exact eq addr.symm
      simp [scatter, eq, ih ((List.mem_cons.mp mem).resolve_left ne)]

/-- A wave can advance its next event at a minimum PC in a uniform program:
all peers have reached this barrier, or have already passed it. Pending work
at a zero wait must eventually retire (fairness); no divergent paths here. -/
theorem uniform_progress (pc : Fin (n+1) → Nat) (len : Nat) (unfinished : ∃ w, pc w < len) :
    ∃ w, pc w < len ∧ ∀ v, pc w ≤ pc v := by
  induction len using Nat.strongRecOn with
  | ind len ih =>
    obtain ⟨w, hw⟩ := unfinished
    by_cases lower : ∃ v, pc v < pc w
    · obtain ⟨u, hu, low⟩ := ih (pc w) hw lower
      exact ⟨u, Nat.lt_trans hu hw, low⟩
    · exact ⟨w, hw, fun v => Nat.le_of_not_lt (fun h => lower ⟨v,h⟩)⟩

/-- Abstract outstanding operations: VM (true) and LDS/SMEM (false). -/
structure Cursor where
  pc : Nat
  vm : Nat
  lds : Nat

inductive Move (s : List (Event Bool)) (peersArrived : Prop) : Cursor → Cursor → Prop where
  | retireVM : Move s peersArrived ⟨p,v+1,l⟩ ⟨p,v,l⟩
  | retireLDS : Move s peersArrived ⟨p,v,l+1⟩ ⟨p,v,l⟩
  | issue (h : s[p]? = some (.issue c)) : Move s peersArrived ⟨p,v,l⟩
      ⟨p+1, v + (if c then 1 else 0), l + (if c then 0 else 1)⟩
  | advance (h : s[p]? = some op) (ok : match op with
      | .waitZero c => (if c then v else l) = 0 | .barrier => peersArrived
      | .other => True | .issue _ => False) : Move s peersArrived ⟨p,v,l⟩ ⟨p+1,v,l⟩

def Cursor.rank (len : Nat) (q : Cursor) := 2*(len-q.pc) + q.vm + q.lds

theorem move_decreases (h : Move s arrived a b) : b.rank s.length < a.rank s.length := by
  cases h with
  | retireVM | retireLDS => dsimp only [Cursor.rank]; omega
  | @issue p v l c h =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h
    cases c
    · change 2*(s.length-(p+1)) + (v+0) + (l+1) < 2*(s.length-p)+v+l; omega
    · change 2*(s.length-(p+1)) + (v+1) + (l+0) < 2*(s.length-p)+v+l; omega
  | advance h _ => obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h; dsimp only [Cursor.rank]; omega

/-- No unfinished uniform group is stuck. At exit outstanding work can still retire. -/
theorem group_progress (s : List (Event Bool)) (q : Fin (n+1) → Cursor)
    (unfinished : ∃ w, (q w).rank s.length ≠ 0) :
    ∃ w b, Move s (∀ v, (q w).pc ≤ (q v).pc) (q w) b := by
  by_cases pending : ∃ w, 0 < (q w).vm ∨ 0 < (q w).lds
  · obtain ⟨w, hw⟩ := pending
    refine ⟨w, ?_⟩
    cases eq : q w with | mk p v l =>
      rw [eq] at hw
      cases v with
      | succ v => exact ⟨_, Move.retireVM⟩
      | zero => cases l with
        | succ l => exact ⟨_, Move.retireLDS⟩
        | zero => simp at hw
  · have zero (w) : (q w).vm = 0 ∧ (q w).lds = 0 := by
      have hn : ¬ (0 < (q w).vm ∨ 0 < (q w).lds) := fun h => pending ⟨w,h⟩
      exact ⟨Nat.eq_zero_of_not_pos (fun h => hn (.inl h)), Nat.eq_zero_of_not_pos (fun h => hn (.inr h))⟩
    obtain ⟨u, hu⟩ := unfinished
    have lt : (q u).pc < s.length := by have := zero u; unfold Cursor.rank at hu; omega
    obtain ⟨w, hw, minPC⟩ := uniform_progress (fun w => (q w).pc) _ ⟨u, lt⟩
    have atPC := List.getElem?_eq_getElem hw
    have z := zero w
    refine ⟨w, ?_⟩
    generalize he : s[(q w).pc] = op at atPC
    cases op with
    | issue c => exact ⟨_, Move.issue atPC⟩
    | barrier => exact ⟨_, Move.advance atPC minPC⟩
    | other => exact ⟨_, Move.advance atPC trivial⟩
    | waitZero c => exact ⟨_, Move.advance atPC (by cases c <;> simp [z])⟩

/-- Updating one wave decreases total rank; omitted idle/stuttering ticks need
weak fairness for this bound on counted moves to imply wall-clock progress. -/
theorem group_decreases (h : Move s arrived a b) (pre post : List Cursor) :
    ((pre ++ b :: post).map (Cursor.rank s.length)).sum <
    ((pre ++ a :: post).map (Cursor.rank s.length)).sum := by
  induction pre with
  | nil => simpa using Nat.add_lt_add_right (move_decreases h) ((post.map (Cursor.rank s.length)).sum)
  | cons q _ ih => simpa using Nat.add_lt_add_left ih (q.rank s.length)

-- Same LDS slot, old read at event 0 and next epoch overwrite at event 2.
-- Both waves drain their own reads, but the fast wave can overwrite early.
theorem premature_reuse :
    let s : List (Event Bool) := [.issue false, .waitZero false, .issue false]
    ∃ e : Execution Bool s, Ready s 0 2 ∧ e.issue false 2 < e.complete true 0 := by
  let skew (w : Bool) := if w then 10 else 0
  refine ⟨{issue := fun w i => skew w + 3*i, ret := fun w i => skew w + 3*i+2,
           complete := fun w i => skew w + 3*i+1, issue_return := ?_, issue_complete := ?_,
           in_wave := ?_, zero := ?_, rendezvous := ?_}, by decide, by change 6 < 11; decide⟩
  · intros; omega
  · intros; omega
  · intros; omega
  · intros; omega
  · intro w v b hb; exact False.elim ((by decide : ∀ i : Fin 3,
      ([.issue false, .waitZero false, .issue false] : List (Event Bool))[i] ≠ .barrier) b hb)

theorem retired_before_reuse (e : Execution Wave ([.issue c, .waitZero c, .barrier, .issue c] : List (Event Bool)))
    (w v : Wave) : e.complete w 0 < e.issue v 3 := by
  apply published_before_consume e _ w v
  cases c <;> decide

/-- Alternating reads and overwrites on the same slot have the same counter
class. Project away arithmetic; n counts phases, not instructions or cycles. -/
def ldsPhases (n : Nat) : List (Event Bool) := List.ofFn fun i : Fin (3*n) =>
  if i.val%3 = 0 then .issue false else if i.val%3 = 1 then .waitZero false else .barrier

theorem phase_before_next (h : k+1 < n) (e : Execution Wave (ldsPhases n)) (w v : Wave) :
    e.complete w (3*k) < e.issue v (3*(k+1)) := by
  apply published_before_consume e _ w v
  have len : (ldsPhases n).length = 3*n := by simp [ldsPhases]
  have b : 3*k+2 < (ldsPhases n).length := by omega
  have z : 3*k+1 < (ldsPhases n).length := by omega
  refine ⟨by omega, ⟨_, b⟩, ?_, by change 3*k+2 < 3*(k+1); omega, b,
    ⟨_, z⟩, Nat.lt_succ_self _, Nat.lt_succ_self _, ?_⟩
  · simp [ldsPhases]
  · rw [List.getElem?_eq_getElem (show 3*k < (ldsPhases n).length by omega)]
    simp [ldsPhases, Drains]

/-- Between rendezvous a peer can pause before issue. This witness even
retires every access before its own wave proceeds; no delayed retirement or
scheduler starvation is needed. Outside the interval all waves agree again. -/
theorem overtake {s : List (Event κ)} (slow : Wave → Bool) (w v : Wave)
    (hw : slow w = false) (hv : slow v = true) (pq : p ≤ q)
    (noMeet : ∀ i : Fin s.length, p ≤ i.val → i.val ≤ q → s[i] ≠ .barrier) :
    ∃ e : Execution Wave s, e.complete w q < e.issue v p := by
  let delay := fun x i => if p ≤ i ∧ (slow x = true ∨ q < i) then 3*q+3 else 0
  have mono (x) {i j : Nat} (h : i ≤ j) : delay x i ≤ delay x j := by
    by_cases hi : p ≤ i ∧ (slow x = true ∨ q < i)
    · have hj := And.intro (Nat.le_trans hi.1 h) (hi.2.imp_right (fun hh => Nat.lt_of_lt_of_le hh h))
      simp [delay,hi,hj]
    · simp [delay,hi]
  refine ⟨{ issue := fun x i => 3*i + delay x i, ret := fun x i => 3*i+delay x i+2,
            complete := fun x i => 3*i+delay x i+1, issue_return := ?_, issue_complete := ?_,
            in_wave := ?_, zero := ?_, rendezvous := ?_ }, ?_⟩
  · intros; omega
  · intros; omega
  · intro x i j h _; have := mono x (Nat.le_of_lt h); omega
  · intro x i j h _; have := mono x (Nat.le_of_lt h); omega
  · intro x y b hb
    by_cases lo : p ≤ b.val
    · have hi : q < b.val := by apply Nat.lt_of_not_ge; intro h; exact noMeet b lo h hb
      simp [delay,lo,hi]
    · simp [delay,lo]
  · simp [delay,hw,hv,pq]; omega

end RocmLeanVerify
