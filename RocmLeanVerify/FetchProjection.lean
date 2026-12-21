import RocmLeanVerify.Ingress

/-! Relate bounded window certificates to the PC-fetch interpreter. Ending a
window (possibly at a loop latch) is not the same as having executed ENDPGM:
the theorem requires a halted final state. Branches may skip variable-length
rows, but only an actual instruction start can be used for a step. -/
namespace RocmLeanVerify.Ingress

private def At (text : Array (List Nat)) (base pc : Nat) (row : List Nat) :=
  base ≤ pc ∧ (pc-base)%4=0 ∧ text[(pc-base)/4]?=some row ∧ row≠[]

private def Bound (text : Array (List Nat)) (base : Nat) (pc : Nat) : List (List Nat) → Prop
  | [] => True
  | row::rest => At text base pc row ∧ Bound text base (pc+4*row.length) rest

private theorem stop (h : s.halted) : execute args text base 0 pc s = .halted pc s [] := by
  simp [execute,h,Id.run,pure]

private theorem advance (atPC : At text base pc row) (live : s.halted=false)
    (h : step args pc s row = some (target,event,out))
    (tail : execute args text base fuel target out = .halted finish final es) :
    execute args text base (fuel+1) pc s = .halted finish final (event.elim es (· :: es)) := by
  obtain ⟨le,align,fetch,nonempty⟩ := atPC
  simp [execute,live,Nat.not_lt_of_ge le,align,fetch,nonempty,h,tail,Id.run,pure,bind]

private theorem step_live (h : step args pc s row = some result) : s.halted=false := by
  cases live : s.halted with
  | false => rfl
  | true => change (if s.halted then none else _) = some result at h; rw [if_pos live] at h; contradiction

private theorem window_fetch {rows : List (List Nat)} (bound : Bound text base pc rows)
    (h : runRows full args pc skip s rows = some (finish,es,final)) (end_ : final.halted) :
    ∃ fuel, execute args text base fuel (pc+skip) s = .halted finish final es := by
  induction rows generalizing pc skip s finish final es with
  | nil => simp [runRows] at h; obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨0,stop end_⟩
  | cons row rows ih =>
    obtain ⟨here,rest⟩ := bound
    cases row with
    | nil => simp [runRows] at h
    | cons w ws =>
      simp only [runRows] at h
      split at h
      · rename_i skipped
        simp [guard] at h; split at h <;> try contradiction
        obtain ⟨n,ok⟩ := ih rest h end_
        simp only [List.length_cons] at ok
        exact ⟨n,by rwa [show pc+4*(ws.length+1)+(skip-4*(ws.length+1))=pc+skip by omega] at ok⟩
      · rename_i noSkip
        have zero : skip=0 := by simpa using noSkip
        subst skip; simp only [Nat.add_zero]
        simp [guard] at h
        split at h <;> try contradiction
        cases hs : step args pc s (w::ws) with
        | none => simp [hs] at h
        | some result =>
          obtain ⟨target,event,out⟩ := result
          simp [hs] at h
          split at h <;> try contradiction
          simp only [Option.bind_some] at h
          split at h
          · split at h <;> try contradiction
            simp at h; obtain ⟨rfl,rfl,rfl⟩ := h
            exact ⟨1,by cases event <;> exact advance here (step_live hs) hs (stop end_)⟩
          · rename_i forward
            cases hr : runRows full args (pc+4*(w::ws).length) (target-(pc+4*(w::ws).length)) out rows with
            | none => simp [List.length_cons] at hr; simp [hr] at h
            | some result =>
              obtain ⟨endPC,tail,st⟩ := result
              obtain ⟨n,ok⟩ := ih rest hr (by simp [List.length_cons] at hr; simp [hr] at h; simp_all)
              simp only [List.length_cons] at ok hr
              simp [hr] at h; obtain ⟨rfl,rfl,rfl⟩ := h
              rw [show pc+4*(ws.length+1)+(target-(pc+4*(ws.length+1)))=target by omega] at ok
              exact ⟨n+1,advance here (step_live hs) hs ok⟩

private theorem layout (base : Nat) (pre : List (List Nat)) (rows : List (List Nat))
    (well : ∀ r ∈ rows, r ≠ []) : Bound ((pre ++ (image rows).toList).toArray) base (base+4*pre.length) rows := by
  induction rows generalizing pre with
  | nil => trivial
  | cons row rest ih =>
    have ne := well row (by simp)
    let padding := row :: List.replicate (row.length-1) ([] : List Nat)
    have size : padding.length=row.length := by
      simp [padding]; have := List.length_pos_iff.mpr ne; omega
    have tail := ih (pre++padding) (fun r hr => well r (by simp [hr]))
    simp only [List.length_append,size,Nat.mul_add] at tail
    constructor
    · refine ⟨by omega,by simp,?_,ne⟩
      simp [image]
    · simpa [image,padding,List.append_assoc,Nat.add_assoc] using tail

/-- A complete window certificate refines an actual sequence of machine
fetches at its bound entry. No assumption about the trace, payloads, register
values, or the number of skipped words; equality includes the final state. -/
theorem halted_fetch (well : ∀ r ∈ rows, r ≠ [])
    (checked : runRows full args base 0 s rows = some (finish,es,final)) (halted : final.halted) :
    ∃ fuel, execute args (image rows) base fuel base s = .halted finish final es := by
  have bound : Bound (image rows) base base rows := by simpa using layout base [] rows well
  simpa using window_fetch bound checked halted

#print axioms halted_fetch
end RocmLeanVerify.Ingress
