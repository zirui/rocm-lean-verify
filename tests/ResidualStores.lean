import BiasWords
import RocmLeanVerify.VMStore
import RocmLeanVerify.Memory
import RocmLeanVerify.Retirement

namespace ResidualStores
open RocmLeanVerify Ingress Packed

private def x := 0x100001000
private def r := 0x100010000
private def xp := 0x100020000

-- V5 preload: six pointers, X/R row strides, group X. Later SMEM loads
-- output strides from the caller. Unknown scalar arguments remain unknown.
private def args (off : Nat) := if off==56 || off==60 then some 4096 else none

private def entry (w : Fin 8) : State :=
  let sg := fun i => match i with
    | 2 => some 0x1000 | 4 => some 0x10000 | 6 => some 0x30000 | 8 => some 0x40000 | 10 => some 0x20000
    | 12 => some 0x50000 | 3|5|7|9|11|13 => some 1 | 14|15 => some 4096 | 16 => some 0 | _ => none
  {r:=sg, v:=fun i l => if i==0 then some (64*w.val+l) else none, readVM:=some (fun _ => none),fpMode:=some 0xf0}

private def beforeWait (w : Fin 8) (body := residualIssued) := do
  let (pc,_,s) ← Ingress.run args 0x100 0 (entry w) (residualSetup++body)
  guard (pc==0x214)
  return s

private def column (w : Fin 8) (l : Fin 64) (j : Nat) := 4*(64*w.val+l.val) + j%4 + 2048*(j/4)

private def expected (w : Fin 8) (l : Fin 64) := (List.range 8).map fun j =>
  let col := column w l j
  (xp+4*col,Term.add (.live (x+4*col)) (.live (r+4*col)))

-- Complete projection of both residual stores, including the input issue
-- stream, partial/zero waits, operand pairs and output descriptor/address.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem writes : ∀ w : Fin 8, (beforeWait w).any (fun s => (List.finRange 64).all fun l =>
    VMStore.run s l 0x214 s.vmQueue (fun _ => none) [] residualWriteback == some (expected w l)) := by
  intro w
  have casesW : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 := by omega
  rcases casesW with h|h|h|h|h|h|h|h <;> subst w <;> decide +kernel

-- Every logical residual has exactly one writer; this is not eight samples of a 4K row.
theorem layout (col : Fin 4096) : ∃ w : Fin 8, ∃ l : Fin 64, ∃ j : Fin 8,
    column w l j = col.val ∧ ∀ w' l' (j' : Fin 8), column w' l' j' = col.val → w'=w ∧ l'=l ∧ j'=j := by
  refine ⟨⟨col.val%2048/256,by omega⟩,⟨col.val/4%64,by omega⟩,⟨col.val%4+4*(col.val/2048),by omega⟩,?_,?_⟩
  · simp [column]; omega
  · intro w' l' j' same; simp only [column] at same
    refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩ <;> dsimp only <;> omega

theorem output (col : Fin 4096) (input : Nat → Int) :
    ∃ w : Fin 8, ∃ l : Fin 64, ∃ writesAt : List VMStore.Write,
      ((beforeWait w).bind fun s => VMStore.run s l 0x214 s.vmQueue (fun _ => none) [] residualWriteback) = some writesAt ∧
      ∃ expr, (xp+4*col.val,expr) ∈ writesAt ∧
        Packed.eval input (fun _ => 0) (fun _ _ _ => 0) expr = Fused.rounded ((input (x+4*col.val)+input (r+4*col.val))*Fused.unit) := by
  obtain ⟨w,l,j,hcol,_⟩ := layout col
  refine ⟨w,l,expected w l,?_,.add (.live (x+4*col.val)) (.live (r+4*col.val)),?_,rfl⟩
  · have h := writes w
    cases hs : beforeWait w with
    | none => simp [hs] at h
    | some s => simp only [hs,Option.any_some,List.all_eq_true] at h
                simpa using h l ((by decide : ∀ k : Fin 64, k ∈ List.finRange 64) l)
  · exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,by simp [hcol]⟩

-- Weakening vmcnt(1) to vmcnt(2) leaves the third packet (R) outstanding.
example : ((beforeWait 0).bind fun s => VMStore.run s 0 0x214 s.vmQueue (fun _ => none) []
    (residualWriteback.set 0 [0xbf8c0f72])).isNone := by decide +kernel

-- A ready but unbound pair (v100:v101) is not a known symbolic input either.
example : ((beforeWait 0).bind fun s => VMStore.run s 0 0x214 s.vmQueue (fun _ => none) []
    [residualWriteback[0]!,[0xd3b24000,0x18024964]]).isNone := by decide +kernel

private def program := residualSetup ++ residualIssued ++ residualWriteback ++ residualSuffix
private def storeTrace (w : Fin 8) (code := program) := do
  let (pc,es,s) ← Ingress.runRows false args 0x100 0 (entry w) code
  guard (pc==0x3e0 && s.halted && s.vmQueue.isEmpty && s.pending.isEmpty && s.dsQueue.isEmpty)
  return fun l : Fin 64 => es.filterMap fun (f : Nat → Option Act) => match f l.val with
    | some (.vmStore _ _ words a) => some (a,words)
    | _ => none

private def globalWrites (w : Fin 8) (l : Fin 64) :=
  let off := 16*(64*w.val+l.val)
  [(xp+off,16),(xp+8192+off,16),(0x100040000+off,16),(0x100042000+off,16)] ++
    (if w.val==0 && l.val==0 then [(0x100050000,4)] else [])

-- Frame of every global store, not a theorem about the value of RSTD/Y.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem frame : ∀ w : Fin 8, (storeTrace w).any (fun trace =>
    (List.finRange 64).all fun l => trace l == globalWrites w l) := by
  intro w
  have casesW : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 := by omega
  rcases casesW with h|h|h|h|h|h|h|h <;> subst w <;> decide +kernel

private def timingOps := (residualIssued++residualWriteback).map fun row =>
  if (loadRegs row).isSome || row.headD 0 / 4096 == 0xe07c1 then Retirement.Op.vm
  else if row.headD 0 / 16 == 0xbf8c0f7 then .waitVM (row.headD 0 % 16) else .other

theorem operands_ready (t : Retirement.Timing W timingOps) (w : W) :
    (∀ j, 0<j → j≤3 → t.vm w j < t.issue w 34) ∧ (∀ j, 0<j → j≤4 → t.vm w j < t.issue w 37) := by
  exact ⟨(Retirement.frontiers t 34 (by decide)).localVM w,(Retirement.frontiers t 37 (by decide)).localVM w⟩
example : Nonempty (Retirement.Timing (Fin 8) timingOps) := ⟨Retirement.eager _ _⟩

private def outputByte (a : Nat) := (xp≤a ∧ a<xp+16384) ∨ (0x100040000≤a ∧ a<0x100044000) ∨
  (0x100050000≤a ∧ a<0x100050004)

theorem store_bound (w : Fin 8) (l : Fin 64) (h : (storeTrace w).map (fun f => f l) = some pairs)
    (access : (addr,n) ∈ pairs) (byte : j<n) : outputByte (addr+j) := by
  have cert := frame w
  cases s : storeTrace w with
  | none => simp [s] at h
  | some f =>
    simp only [s,Option.any_some,List.all_eq_true] at cert
    have eq := cert l ((by decide : ∀ k : Fin 64, k ∈ List.finRange 64) l)
    simp [s] at h; subst pairs; rw [beq_iff_eq.mp eq] at access
    simp [globalWrites] at access
    rcases access with h|h|h|h|h <;> simp_all [outputByte,xp] <;> omega

-- For any retirement order and arbitrary store payloads, all observed global
-- bytes outside the three output spans retain their initial values.
theorem unchanged (history : List Memory.Write) (traced : ∀ v ∈ history, v.space = .global →
    ∃ w l pairs n, ((storeTrace w).map fun f => f l) = some pairs ∧ (v.addr,n) ∈ pairs ∧ v.bytes.length=n)
    (outside : ¬outputByte address) :
    Memory.ReadsByte before history init ⟨.global,address,wave,lane,stamp⟩ 0 value ↔ init .global address = some value := by
  apply Memory.frame_byte
  intro v hv; by_cases sp : v.space = .global
  · obtain ⟨w,l,pairs,n,cert,hp,size⟩ := traced v hv sp
    by_cases low : v.addr ≤ address
    · have bound : v.bytes.length ≤ address-v.addr := Nat.le_of_not_gt (by
        intro lt; have inside := store_bound w l cert hp (j:=address-v.addr) (by omega)
        exact outside (by simpa [Nat.add_sub_of_le low] using inside))
      simp [Memory.Write.byte,guard,sp,low,List.getElem?_eq_none bound]
    · simp [Memory.Write.byte,guard,sp,low]
  · simp [Memory.Write.byte,guard,sp]

-- An address displacement can change the whole-entry frame even when all
-- reductions and the residual prefix are untouched. Shift first Y store by 16B.
example : ((storeTrace 0 (residualSetup++residualIssued++residualWriteback++
    residualSuffix.set 51 [0xe07c1010,0x80020212])).map (fun f => f 0)) =
    some [(xp,16),(xp+8192,16),(0x100040010,16),(0x100042000,16),(0x100050000,4)] := by decide +kernel

-- Alter only the compare's RHS from v1 to v0: multiple lanes satisfy the
-- predicate. A mere test that all RSTD stores stay in bounds would miss it.
example : ((storeTrace 0 (residualSetup++residualIssued.set 32 [0x7d940080]++residualWriteback++residualSuffix)).map
    (fun f => (f 32).getLast?)) = some (some (0x100050000,4)) := by decide +kernel

-- Re-test after the original frozen refusal (+0x1e8, half conversion).
-- The half build packs eight columns into one packet. The issued stores differ
-- from the f32 case; a fresh contract must not replay its expected offsets.
private def halfFrameOK (w : Fin 8) (code := halfFrameSetup++halfFrameTail) :=
  match execute args (image code) 0x100 256 0x100 (entry w) with
  | .halted pc s es => pc==0x450 && s.vmQueue.isEmpty && s.dsQueue.isEmpty && (List.finRange 64).all (fun l =>
      let off := 16*(64*w.val+l.val)
      (es.filterMap fun (f : Nat → Option Act) => match f l.val with
        | some (.vmStore _ _ n a) => some (a,n) | _ => none) ==
        [(xp+off,16),(0x100040000+off,16)] ++ (if w.val==0 && l.val==0 then [(0x100050000,4)] else []))
  | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem half_frame : ∀ w : Fin 8, halfFrameOK w := by
  intro w; have casesW : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 := by omega
  rcases casesW with h|h|h|h|h|h|h|h <;> subst w <;> decide +kernel

private def layerArgs (off : Nat) : Option Nat := match off with
  | 56 => some 0x8000 | 60 => some 1 | 64|68|76 => some 64 | 72 => some 2 | 80 => some 0x3727c5ac | _ => none

private def layerEntry (group : Fin 2) (wave : Fin 4) : State :=
  { (entry ⟨wave.val,by omega⟩) with r := fun i => if 2≤i && i<16 then some (if i%2==0 then 0x1000*(i/2) else 1)
                                                  else if i==16 then some group.val else none }

-- Four physical waves cover each width-64 row. Redundant lanes from waves
-- 1..3 address the raw-store OOB sentinel and must emit no global write.
private def layerFrameOK (g : Fin 2) (w : Fin 4) (code := layerFrameSetup++layerFrameTail) :=
  match execute layerArgs (image code) 0x100 4096 0x100 (layerEntry g w) with
  | .halted pc s es => pc==0xc40 && s.halted && (List.finRange 64).all (fun l =>
      let writes := es.filterMap fun (f : Nat → Option Act) => match f l.val with
        | some (.vmStore _ _ words a) => some (a,words) | _ => none
      let off := 4*(64*g.val+l.val)
      writes == (if w.val != 0 then [] else [(0x100004000+off,4)] ++
        (if l.val==0 then [(0x100007000+4*g.val,4),(0x100008000+4*g.val,4)] else []) ++ [(0x100002000+off,4)]))
  | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem layer_frame : ∀ g w, layerFrameOK g w := by
  intro g w; have casesG : g=0 ∨ g=1 := by omega
  have casesW : w=0 ∨ w=1 ∨ w=2 ∨ w=3 := by omega
  rcases casesG with h|h <;> subst g <;> rcases casesW with h|h|h|h <;> subst w <;> decide +kernel

-- Same store, displaced by one FP32 element: the per-row frame fails.
example : !layerFrameOK 0 0 ((layerFrameSetup++layerFrameTail).map fun row =>
    if row==[0xe0701000,0x80060a08] then [0xe0701004,0x80060a08] else row) := by decide +kernel

#print axioms half_frame
#print axioms layer_frame
#print axioms store_bound
#print axioms operands_ready
#print axioms writes
#print axioms unchanged
#print axioms output
#print axioms frame
end ResidualStores
