import RocmLeanVerify.Retirement

/-! Unified PC-indexed issue/completion projection for wait/barrier proofs.
The original protocol cannot express partial waits: erasing them to `.other`
loses a guarantee, it does not silently turn them into a full drain. -/
namespace RocmLeanVerify.Retirement

def erase : Op → Event Bool
  | .vm => .issue true | .ds => .issue false | .waitVM 0 => .waitZero true
  | .waitDS => .waitZero false | .meet => .barrier | _ => .other

def completion {ops : List Op} (t : Timing W ops) (w : W) (p : Nat) :=
  match ops[p]? with
  | some .vm => t.vm w ((ops.take p).count Op.vm+1)
  | some .ds => t.ds w ((ops.take p).count Op.ds+1)
  | _ => t.issue w p

private theorem count_issue {ops : List Op} {kind : Op} {p i : Nat} (hp : ops[p]? = some kind) (lt : p<i) :
    (ops.take p).count kind+1 ≤ (ops.take i).count kind := by
  obtain ⟨bound,e⟩ := List.getElem?_eq_some_iff.mp hp
  have h := (List.take_prefix_take_left (l:=ops) (show p+1≤i by omega)).count_le kind
  simpa [List.take_succ_eq_append_getElem bound,e] using h

private theorem count_at (ops : List Op) :
    (ops.foldl Count.step ({}:Count)).vm = ops.count .vm ∧ (ops.foldl Count.step ({}:Count)).ds = ops.count .ds := by
  simpa using counts ops {}

private theorem drains_erase (x : Option Op) (y : Op) (h : Drains (x.map erase) (erase y)) :
    (x=some .vm ∧ y=.waitVM 0) ∨ (x=some .ds ∧ y=.waitDS) := by
  cases y with
  | waitVM n => cases n <;> cases x with
                  | none => contradiction
                  | some op => cases op <;> first | contradiction | (solve | simp_all [erase,Drains]) | (rename_i k; cases k <;> contradiction)
  | _ => cases x with
         | none => contradiction
         | some op => cases op <;> first | contradiction | (solve | simp_all [erase,Drains]) | (rename_i k; cases k <;> contradiction)

def project (t : Timing W ops) : Execution W (ops.map erase) where
  issue := t.issue; ret := t.ret; complete := completion t
  issue_return := fun w i _ => (t.localStep w i).1
  issue_complete := by
    intro w p c eq; rw [List.getElem?_map] at eq
    cases h : ops[p]? with
    | none => simp [h] at eq
    | some op => cases op <;> simp_all [completion,erase] <;> first | exact t.vmAfterIssue w p h | exact t.dsAfterIssue w p h | split at eq <;> contradiction
  in_wave := by
    intro w i j lt _
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases same : i=j
      · subst j; exact (t.localStep w i).2
      · exact Nat.lt_trans (ih (by omega) (by omega)) (Nat.lt_of_le_of_lt (t.localStep w j).1 (t.localStep w j).2)
  zero := by
    intro w p i lt drain
    have ib : i.val<ops.length := by simpa using i.isLt
    change Drains (ops.map erase)[p]? (ops.map erase)[i.val] at drain
    rw [List.getElem?_map,List.getElem_map] at drain
    rcases drains_erase _ _ drain with ⟨h,y⟩|⟨h,y⟩
    · simp only [completion,h]
      apply t.fifoWait w i 0 _ ((List.getElem?_eq_getElem ib).trans (congrArg some y)) (by omega)
      rw [(count_at _).1,Nat.sub_zero]; exact count_issue h lt
    · simp only [completion,h]
      apply t.dsWait w i _ ((List.getElem?_eq_getElem ib).trans (congrArg some y)) (by omega)
      rw [(count_at _).2]; exact count_issue h lt
  rendezvous := by
    intro w v i bar
    change (ops.map erase)[i.val] = .barrier at bar
    rw [List.getElem_map] at bar
    have inRange : i.val<ops.length := by simpa using i.isLt
    apply t.rendezvous w v
    rw [List.getElem?_eq_getElem inRange]; congr 1
    cases y : ops[i.val] <;> simp [y,erase] at bar ⊢ <;> split at bar <;> contradiction

#print axioms project
end RocmLeanVerify.Retirement
