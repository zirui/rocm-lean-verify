import RocmLeanVerify.Packets

/-! Divergent *finite paths* through the workgroup barrier protocol. Count
barrier visits, not static PCs. A terminated wave no longer participates;
reaching the end with outstanding operations is not termination. -/
namespace RocmLeanVerify.Workgroup

abbrev Wave := List (Event Bool) × Cursor
private def rank (w : Wave) := w.2.rank w.1.length
private def phase (w : Wave) := ((w.1.take w.2.pc).count .barrier)
private def waiting (w : Wave) := w.1[w.2.pc]? = some .barrier
private def arrived (peers : List Wave) (w : Wave) := ∀ v ∈ peers,
  rank v = 0 ∨ phase w < phase v ∨ (phase w = phase v ∧ waiting v)

inductive Next : List Wave → List Wave → Prop where
  | one (pre post : List Wave) (h : Move code (arrived (pre ++ (code,a)::post) (code,a)) a b) :
      Next (pre ++ (code,a)::post) (pre ++ (code,b)::post)

theorem decreases (h : Next g g') : (g'.map rank).sum < (g.map rank).sum := by
  cases h with
  | one pre post move =>
    have lt := move_decreases move
    simp [rank]; omega

private theorem liftMove (h : w ∈ g) (m : Move w.1 (arrived g w) w.2 b) : ∃ g', Next g g' := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
  exact ⟨_, Next.one pre post m⟩

private theorem leastLive {g : List Wave} (live : ∃ w ∈ g, rank w ≠ 0) :
    ∃ w ∈ g, rank w ≠ 0 ∧ ∀ v ∈ g, rank v ≠ 0 → phase w ≤ phase v := by
  obtain ⟨w,mem,nz⟩ := live
  suffices ∀ n, ∀ w ∈ g, rank w ≠ 0 → phase w = n →
      ∃ u ∈ g, rank u ≠ 0 ∧ ∀ v ∈ g, rank v ≠ 0 → phase u ≤ phase v from this _ w mem nz rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hw nonzero hn
    by_cases lower : ∃ v ∈ g, rank v ≠ 0 ∧ phase v < n
    · obtain ⟨v,hv,hz,lt⟩ := lower; exact ih _ lt _ hv hz rfl
    · exact ⟨w,hw,nonzero,fun v hv hz => Nat.le_of_not_gt fun lt => lower ⟨v,hv,hz,hn ▸ lt⟩⟩

private theorem localMove (w : Wave) (live : rank w ≠ 0) (canMeet : waiting w → arrived g w) :
    ∃ b, Move w.1 (arrived g w) w.2 b := by
  obtain ⟨code,p,vm,lg⟩ := w
  cases vm with
  | succ n => exact ⟨_,Move.retireVM⟩
  | zero => cases lg with
    | succ n => exact ⟨_,Move.retireLDS⟩
    | zero =>
      have lt : p < code.length := by simp [rank,Cursor.rank] at live; omega
      have hp := List.getElem?_eq_getElem lt
      cases eq : code[p] with
      | issue c => exact ⟨_,Move.issue (hp.trans (congrArg some eq))⟩
      | barrier => exact ⟨_,Move.advance (hp.trans (congrArg some eq)) (canMeet (hp.trans (congrArg some eq)))⟩
      | other => exact ⟨_,Move.advance (hp.trans (congrArg some eq)) trivial⟩
      | waitZero c => exact ⟨_,Move.advance (hp.trans (congrArg some eq)) (by cases c <;> rfl)⟩

theorem progress {g : List Wave} (live : ∃ w ∈ g, rank w ≠ 0) : ∃ g', Next g g' := by
  by_cases free : ∃ w ∈ g, rank w ≠ 0 ∧ ¬waiting w
  · obtain ⟨w,hw,nz,free⟩ := free
    obtain ⟨b,m⟩ := localMove w nz (g:=g) (fun h => (free h).elim)
    exact liftMove hw m
  · obtain ⟨w,hw,nz,smallest⟩ := leastLive live
    obtain ⟨b,m⟩ := localMove w nz (g:=g) (by
      intro _ v hv; by_cases done_ : rank v=0
      · exact Or.inl done_
      · have le := smallest v hv done_
        have waits : waiting v := Classical.byContradiction fun h => free ⟨v,hv,done_,h⟩
        exact Or.inr ((Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,waits⟩)))
    exact liftMove hw m

inductive Path : List Wave → List Wave → Prop where
  | nil : Path g g
  | cons : Next g u → Path u v → Path g v

theorem complete (g : List Wave) : ∃ done_, Path g done_ ∧ ∀ w ∈ done_, rank w = 0 := by
  generalize eq : (g.map rank).sum = n
  induction n using Nat.strongRecOn generalizing g with
  | ind n ih =>
    by_cases live : ∃ w ∈ g, rank w ≠ 0
    · obtain ⟨u,move⟩ := progress live
      have lt := decreases move
      obtain ⟨v,path,done_⟩ := ih _ (eq ▸ lt) u rfl
      exact ⟨v,.cons move path,done_⟩
    · exact ⟨g,.nil,fun w hw => Classical.byContradiction fun nz => live ⟨w,hw,nz⟩⟩

/-- Infinite idle ticks are outside `Next`. Scheduler/retirement fairness is
needed to turn this counted-step theorem into a hardware progress guarantee. -/
theorem no_infinite_moves (states : Nat → List Wave) : ¬∀ t, Next (states t) (states (t+1)) := by
  intro moves
  have bound (i : Nat) : ((states i).map rank).sum + i ≤ ((states 0).map rank).sum := by
    induction i with
    | zero => simp
    | succ i ih => have := decreases (moves i); omega
  have := bound (((states 0).map rank).sum+1); omega

-- Barrier PCs may differ; a terminated peer is ignored. A live peer still
-- executing other work in the same generation prevents premature release.
private def atBar : Wave := ⟨[.other,.barrier],⟨1,0,0⟩⟩
private def peer (p vm lg : Nat) : Wave := ⟨[.barrier,.other,.barrier],⟨p,vm,lg⟩⟩
example : arrived [atBar,peer 0 0 0] atBar ∧ arrived [atBar,peer 3 0 0] atBar := by
  simp [arrived,atBar,peer,rank,Cursor.rank,phase,waiting]
example : ¬arrived [atBar,([.other,.barrier],⟨0,0,0⟩)] atBar := by
  intro h; have edge := h ([.other,.barrier],⟨0,0,0⟩) (by simp)
  simp [atBar,rank,Cursor.rank,phase,waiting] at edge

-- A VM drain permits progress with pending LDS, not the converse. Barriers
-- themselves do not retire requests, and wait/retire steps are per wave.
example : Move [.waitZero true] False ⟨0,0,1⟩ ⟨1,0,1⟩ := .advance rfl rfl
theorem wait_requires_zero (m : Move code meet a b) (advance : a.pc < b.pc)
    (inst : code[a.pc]? = some (.waitZero c)) : (if c then a.vm else a.lds) = 0 := by
  cases m with
  | retireVM | retireLDS => exact (Nat.lt_irrefl _ advance).elim
  | issue h => rw [h] at inst; cases inst
  | advance h ok => rw [h] at inst; cases inst; exact ok

example : ¬ Move [.waitZero false] False ⟨0,0,1⟩ ⟨1,0,1⟩ := fun m =>
  (by decide : (1:Nat) ≠ 0) (wait_requires_zero m (by decide) (c:=false) rfl)

#print axioms complete
end RocmLeanVerify.Workgroup
