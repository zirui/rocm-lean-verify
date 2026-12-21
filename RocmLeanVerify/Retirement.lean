import RocmLeanVerify

/-! Per-wave issue ordinals are one-based. A partial VM wait gives a local
prefix only for an ordered VM stream. Rendezvous publishes prefixes, not
outstanding requests. Times are abstract and need not advance in lockstep. -/
namespace RocmLeanVerify.Retirement

inductive Op where | vm | ds | waitVM (limit : Nat) | waitDS | meet | other
  deriving DecidableEq
structure Count where
  vm : Nat := 0
  ds : Nat := 0
  vmDone : Nat := 0
  dsDone : Nat := 0
  vmPub : Nat := 0
  dsPub : Nat := 0
  deriving Inhabited, DecidableEq, Repr

def Count.step (c : Count) : Op → Count
  | .vm => {c with vm:=c.vm+1} | .ds => {c with ds:=c.ds+1}
  | .waitVM n => {c with vmDone:=max c.vmDone (c.vm-n)}
  | .waitDS => {c with dsDone:=c.ds}
  | .meet => {c with vmPub:=c.vmDone,dsPub:=c.dsDone}
  | .other => c

-- The return of a uniform instruction precedes the next local issue. Wait
-- axioms only constrain completion on the *issuing* wave. No progress axiom.
structure Timing (W : Type) (ops : List Op) where
  issue : W → Nat → Nat
  ret : W → Nat → Nat
  vm : W → Nat → Nat
  ds : W → Nat → Nat
  localStep : ∀ w i, issue w i ≤ ret w i ∧ ret w i < issue w (i+1)
  vmAfterIssue : ∀ w i, ops[i]? = some .vm → issue w i ≤ vm w ((ops.take i).count .vm+1)
  dsAfterIssue : ∀ w i, ops[i]? = some .ds → issue w i ≤ ds w ((ops.take i).count .ds+1)
  rendezvous : ∀ w v i, ops[i]? = some .meet → issue w i ≤ ret v i
  fifoWait : ∀ w i n j, ops[i]? = some (.waitVM n) → 0<j → j ≤ ((ops.take i).foldl Count.step {}).vm-n → vm w j ≤ ret w i
  dsWait : ∀ w i j, ops[i]? = some .waitDS → 0<j → j ≤ ((ops.take i).foldl Count.step {}).ds → ds w j ≤ ret w i

theorem counts (ops : List Op) (c : Count) :
    (ops.foldl Count.step c).vm = c.vm + ops.count .vm ∧ (ops.foldl Count.step c).ds = c.ds + ops.count .ds := by
  induction ops generalizing c with
  | nil => simp
  | cons op ops ih =>
    simp only [List.foldl_cons, (ih (c.step op)).1, (ih (c.step op)).2]
    cases op <;> simp [Count.step,Nat.add_comm,Nat.add_left_comm]

/-- PC of the one-based ordinal, used only for issued operations. -/
private def nthPC (kind : Op) : List Op → Nat → Nat
  | [], _ => 0
  | op::ops,j => if op==kind && j==1 then 0 else 1+nthPC kind ops (if op==kind then j-1 else j)

private theorem nth_before (h : 0 < j) (bound : j ≤ (ops.take i).count kind) : nthPC kind ops j < i := by
  induction ops generalizing i j with
  | nil => simp at bound; omega
  | cons op rest ih =>
    cases i with
    | zero => simp at bound; omega
    | succ i =>
      by_cases same : op=kind
      · subst op; by_cases one : j=1
        · simp [nthPC,one]
        · simp at bound
          have := ih (i:=i) (j:=j-1) (by omega) (by omega)
          simp [nthPC,one]; omega
      · simp [same] at bound
        have := ih h bound; simp [nthPC,same]; omega

/-- Count unfinished one-based ordinals at a wait's return time. Larger
ordinals may retire first except on an explicitly FIFO stream. -/
def pending (doneAt : Nat → Nat) (time : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pending doneAt time n + (decide (time < doneAt (n+1))).toNat

theorem zero_drains (h : pending f time n = 0) (issued : 0<j ∧ j≤n) : f j ≤ time := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases late : time < f (n+1)
    · simp [pending,late] at h
    · simp [pending,late] at h
      by_cases last : j=n+1
      · subst j; exact Nat.le_of_not_gt late
      · exact ih h ⟨issued.1,by omega⟩

theorem fifo_drains (fifo : ∀ a b, 0<a → a≤b → f a ≤ f b) (waited : pending f time n ≤ limit)
    (covered : 0<j ∧ j≤n-limit) : f j ≤ time := by
  apply Nat.le_of_not_gt; intro late
  have tail (m : Nat) (hm : j≤m) : m+1-j ≤ pending f time m := by
    induction m with
    | zero => omega
    | succ m ih =>
      have later := Nat.lt_of_lt_of_le late (fifo j (m+1) covered.1 hm)
      simp [pending,later]; by_cases first : j=m+1
      · omega
      · have := ih (by omega); omega
  have := tail n (by omega); omega

/-- Lift observed counter bounds to the timing contract. No FIFO premise on
LGKM: zero covers all DS completions even if SMEM/messages retired first.
VM FIFO is a premise for ordinary buffer/global operations, not generic FLAT. -/
def Timing.ofCounters (ops : List Op) (issue ret vm ds : W → Nat → Nat)
    (po : ∀ w i, issue w i ≤ ret w i ∧ ret w i < issue w (i+1))
    (issuedVM : ∀ w i, ops[i]? = some .vm → issue w i ≤ vm w ((ops.take i).count Op.vm+1))
    (issuedDS : ∀ w i, ops[i]? = some .ds → issue w i ≤ ds w ((ops.take i).count Op.ds+1))
    (meet : ∀ w v i, ops[i]? = some .meet → issue w i ≤ ret v i)
    (ordered : ∀ w a b, 0<a → a≤b → vm w a ≤ vm w b)
    (vmLimit : ∀ w i k, ops[i]? = some (.waitVM k) → pending (vm w) (ret w i) ((ops.take i).count Op.vm) ≤ k)
    (dsZero : ∀ w i, ops[i]? = some .waitDS → pending (ds w) (ret w i) ((ops.take i).count Op.ds) = 0) : Timing W ops where
  issue := issue; ret := ret; vm := vm; ds := ds; localStep := po
  vmAfterIssue := issuedVM; dsAfterIssue := issuedDS; rendezvous := meet
  fifoWait := by intro w i k j wait pos bound; apply fifo_drains (ordered w) (vmLimit w i k wait); simpa [(counts ..).1,pos] using bound
  dsWait := by intro w i j wait pos bound; apply zero_drains (dsZero w i wait); simpa [(counts ..).2,pos] using bound

-- An integer count alone cannot identify which access retired first.
example : let finish := fun j => if j=1 then 9 else 2
          pending finish 3 2 = 1 ∧ finish 1 > 3 := by decide

private theorem nth_issue (atI : ops[i]?=some kind) : nthPC kind ops ((ops.take i).count kind+1) = i := by
  induction ops generalizing i with
  | nil => simp at atI
  | cons op rest ih =>
    cases i with
    | zero => simp at atI; subst op; simp [nthPC]
    | succ i =>
      have tail : rest[i]?=some kind := by simpa using atI
      by_cases eq : op=kind
      · subst op; simp [nthPC,ih tail]; omega
      · simp [nthPC,eq,ih tail]; omega

/-- A nonvacuous uniform schedule: issue at 3*PC, the corresponding access
completes one tick later, and the wave returns before its next instruction. -/
def eager (W : Type) (ops : List Op) : Timing W ops where
  issue _ i := 3*i
  ret _ i := 3*i+2
  vm _ j := 3*nthPC .vm ops j+1
  ds _ j := 3*nthPC .ds ops j+1
  localStep := by intros; omega
  vmAfterIssue := by intro w i h; rw [nth_issue h]; omega
  dsAfterIssue := by intro w i h; rw [nth_issue h]; omega
  rendezvous := by intros; omega
  fifoWait := by
    intro w i n j _ pos bound
    rw [(counts ..).1] at bound
    have h := nth_before (ops:=ops) (kind:=.vm) (i:=i) pos (by simpa using (Nat.le_trans bound (Nat.sub_le _ n)))
    omega
  dsWait := by
    intro w i j _ pos bound
    rw [(counts ..).2] at bound
    have h := nth_before (ops:=ops) (kind:=.ds) (i:=i) pos (by simpa using bound)
    omega

structure Ready (t : Timing W ops) (i : Nat) (c : Count) : Prop where
  localVM : ∀ w j, 0<j → j≤c.vmDone → t.vm w j < t.issue w i
  localDS : ∀ w j, 0<j → j≤c.dsDone → t.ds w j < t.issue w i
  globalVM : ∀ w v j, 0<j → j≤c.vmPub → t.vm w j < t.issue v i
  globalDS : ∀ w v j, 0<j → j≤c.dsPub → t.ds w j < t.issue v i

/-- A positive published ordinal covers every pair of waves at this program
point, even when they arrive at distinct physical times. -/
theorem frontiers (t : Timing W ops) (i : Nat) (hi : i≤ops.length) :
    Ready t i ((ops.take i).foldl Count.step {}) := by
  induction i with
  | zero => constructor <;> simp <;> intros <;> omega
  | succ i ih =>
    have h : i<ops.length := by omega
    let c := (ops.take i).foldl Count.step ({} : Count)
    have old : Ready t i c := ih (by omega)
    have later := fun w => Nat.lt_of_le_of_lt (t.localStep w i).1 (t.localStep w i).2
    have a := fun w j hp hj => Nat.lt_trans (old.localVM w j hp hj) (later w)
    have b := fun w j hp hj => Nat.lt_trans (old.localDS w j hp hj) (later w)
    have d := fun w v j hp hj => Nat.lt_trans (old.globalVM w v j hp hj) (later v)
    have e := fun w v j hp hj => Nat.lt_trans (old.globalDS w v j hp hj) (later v)
    rw [List.take_succ_eq_append_getElem (by omega),List.foldl_append]
    change Ready t (i+1) (c.step ops[i])
    have atI := List.getElem?_eq_getElem h
    cases op : ops[i] with
    | vm | ds | other => exact ⟨a,b,d,e⟩
    | waitVM n =>
      refine ⟨?_,b,d,e⟩; intro w j hp hj
      change j≤max c.vmDone (c.vm-n) at hj
      have hcases : j≤c.vmDone ∨ j≤c.vm-n := by omega
      rcases hcases with left|right
      · exact a w j hp left
      · exact Nat.lt_of_le_of_lt (t.fifoWait w i n j (by simpa [op] using atI) hp right) (t.localStep w i).2
    | waitDS =>
      refine ⟨a,?_,d,e⟩; intro w j hp hj
      exact Nat.lt_of_le_of_lt (t.dsWait w i j (by simpa [op] using atI) hp hj) (t.localStep w i).2
    | meet =>
      have cross := fun w v => Nat.lt_of_le_of_lt (t.rendezvous w v i (by simpa [op] using atI)) (t.localStep v i).2
      exact ⟨a,b,fun w v j hp hj => Nat.lt_trans (old.localVM w j hp hj) (cross w v),
                 fun w v j hp hj => Nat.lt_trans (old.localDS w j hp hj) (cross w v)⟩

-- A DS read may sample anywhere between issue and completion. WAW orders
-- earlier versions, RAW publishes the chosen one, WAR excludes later ones.
theorem unique_version {W : Type} (time : W → Nat) (generation : W → Nat) (want read : W)
    (issue sample finish : Nat) (inRead : issue≤sample ∧ sample≤finish)
    (ordered : ∀ a b, generation a < generation b → time a < time b)
    (unique : ∀ a b, generation a = generation b → a=b)
    (published : time want < issue) (noReuse : ∀ b, generation want < generation b → finish < time b)
    (visible : time read ≤ sample) (latest : ∀ a, time a ≤ sample → time a ≤ time read) : read=want := by
  apply unique
  rcases Nat.lt_trichotomy (generation read) (generation want) with h|h|h
  · have := ordered _ _ h; have := latest want (by omega); omega
  · exact h
  · have := noReuse _ h; omega

end RocmLeanVerify.Retirement
