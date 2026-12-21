import RocmLeanVerify.FetchProjection
import RocmLeanVerify.Memory
import FrameWords

namespace FrameTransfer
open RocmLeanVerify.Ingress

-- Distinct caller buffers in the same 48-bit aperture. Both launches have two
-- rows. The address projection treats loaded numeric FP data as unknown.
private def launch (quant : Bool) (group wave : Nat) : State :=
  let ptrEnd := if quant then 14 else 10
  {r := fun i => if 2≤i && i<ptrEnd then some (if i%2==0 then 0x10000*(i/2) else 1)
                 else if i==ptrEnd || i==ptrEnd+1 then some (if quant then 64 else 4096)
                 else if i==12 && !quant then some 0x3727c5ac else if i==16 then some group else none
   v := fun i l => if i==0 then some (64*wave+l) else none
   readVM := some (fun _ => none), fpMode := some 0xf0}
private def args (off : Nat) : Option Nat := match off with
  | 56|64 => some 64 | 60 => some 2 | 68 => some 0x3727c5ac | _ => none

-- Each admitted launch reaches endpgm by a forward path. The cut verifier
-- rejects a taken backedge, a mid-instruction branch or early termination.
private def frameAt (args : RF) (s : State) (code : List (List Nat)) (endPC : Nat)
    (expected : Fin 64 → List (Nat × Nat)) :=
  (runRows false args 256 0 s code).any fun (pc,es,out) =>
    pc==endPC && out.halted && (List.finRange 64).all fun l =>
      (es.filterMap fun (f : Nat → Option Act) => match f l.val with
        | some (.vmStore _ _ n a) => some (a,n) | _ => none) == expected l

-- Primus non-residual FP16: no XPR allocation or store. 2 rows × 4096
-- elements; each active lane contributes eight half values in a 16-byte store.
private def rmsFrame (g : Fin 2) (w : Fin 8) (code := rmsOnly) :=
  frameAt args (launch false g w) code 0x37c fun l =>
    [(0x100030000+8192*g.val+16*(64*w.val+l.val),16)] ++
      (if w.val==0 && l.val==0 then [(0x100040000+4*g.val,4)] else [])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem rms_checked : ∀ g w, rmsFrame g w := by
  intro g w
  have hg : g=0 ∨ g=1 := by omega
  have hw : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 := by omega
  rcases hg with h|h <;> subst g <;> rcases hw with h|h|h|h|h|h|h|h <;> subst w <;> decide +kernel

example : !rmsFrame 0 0 (rmsOnly.map (fun row => if row==[0xe07c1000,0x80000212] then [0xe07c1010,0x80000212] else row)) := by decide +kernel

-- The frozen rejection at +0x948 preceded support for the FP max footprint,
-- unknown numerical (non-EXEC) predicate, and raw byte store. Check the whole
-- entry again; widths here are BYTES, not a dword count.
private def quantFrame (g : Fin 2) (w : Fin 4) (code := quantOnly) :=
  frameAt args (launch true g w) code 0xda0 fun l =>
    let col := 64*g.val+l.val
    if w.val != 0 then [] else [(0x100060000+4*col,4)] ++
      (if l.val==0 then [(0x100050000+4*g.val,4)] else []) ++ [(0x100020000+col,1)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem quant_checked : ∀ g w, quantFrame g w := by
  intro g w; have hg : g=0 ∨ g=1 := by omega
  have hw : w=0 ∨ w=1 ∨ w=2 ∨ w=3 := by omega
  rcases hg with h|h <;> subst g <;> rcases hw with h|h|h|h <;> subst w <;> decide +kernel

example : !quantFrame 0 0 (quantOnly.map fun row => if row==[0xe0601000,0x80010100] then [0xe0601001,0x80010100] else row) := by decide +kernel
private def qaEntry (group wave : Nat) : State :=
  {launch true group wave with r := fun i => if 2≤i && i<16 then some (if i%2==0 then 0x10000*(i/2) else 1)
                                            else if i==16 then some group else none}
private def qaArgs (off : Nat) : Option Nat := match off with
  | 56 => some 0x80000 | 60 => some 1 | 64|68|72|80 => some 64 | 76 => some 2 | 84 => some 0x3727c5ac | _ => none
private def bfEntry (group wave : Nat) : State :=
  let s := launch false group wave
  {s with r:=fun i => if i==10 || i==11 then some 128 else s.r i}
-- No change to the step/scoreboard for this held-out build. Full store list,
-- including the FP32 residual and activation scratch before the int8 Y store.
private def qaExpected (g : Fin 2) (w : Fin 4) (l : Fin 64) :=
  let col := 64*g.val+l.val
  if w.val != 0 then [] else [(0x100040000+4*col,4),(0x100080000+4*col,4)] ++
    (if l.val==0 then [(0x100070000+4*g.val,4)] else []) ++ [(0x100020000+col,1)]
private def qaFrame (g : Fin 2) (w : Fin 4) (code := quantAdd) :=
  frameAt qaArgs (qaEntry g w) code 0xf98 (qaExpected g w)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem fused_transfer : ∀ g w, qaFrame g w := by
  intro g w; have hg : g=0 ∨ g=1 := by omega
  have hw : w=0 ∨ w=1 ∨ w=2 ∨ w=3 := by omega
  rcases hg with h|h <;> subst g <;> rcases hw with h|h|h|h <;> subst w <;> decide +kernel

example : !qaFrame 0 0 (quantAdd.map fun row => if row==[0xe0601000,0x80010100] then [0xe0601001,0x80010100] else row) := by decide +kernel

-- Post-freeze extension: 128 BF16 columns, two per lane, one wave per row.
private def bfFrame (g : Fin 2) (code := rmsBF) := frameAt args (bfEntry g 0) code 0x268 fun l =>
  [(0x100030000+256*g.val+4*l.val,4)] ++ (if l.val==0 then [(0x100040000+4*g.val,4)] else [])

theorem bf_checked : ∀ g, bfFrame g := by decide +kernel
example : !bfFrame 0 (rmsBF.map fun r => if r==[0xe0701000,0x80000301] then [0xe0701004,0x80000301] else r) := by decide +kernel
-- Bfrev may read a constant, but not the pending X load destination v2.
theorem bf_pending : (match execute args (image (rmsBF.map fun r => if r==[0x7e0e58bc] then [0x7e0e5902] else r)) 256 4096 256 (bfEntry 0 0) with
    | .unsupported pc => some pc | _ => none) = some 0x154 := by decide +kernel

private def allIssues (g : Fin 2) := (List.finRange 4).flatMap fun w => (List.finRange 64).flatMap (qaExpected g w)
private def outByte (a : Nat) := (0x100040000 ≤ a ∧ a < 0x100040200) ∨ (0x100080000 ≤ a ∧ a < 0x100080200) ∨
  (0x100020000 ≤ a ∧ a < 0x100020080) ∨ (0x100070000 ≤ a ∧ a < 0x100070008)

private theorem outside_issue (outside : ¬outByte a) (p : Nat × Nat) (hp : p ∈ allIssues 0 ++ allIssues 1) :
    a < p.1 ∨ p.1+p.2 ≤ a := by
  have rowBound (g : Fin 2) (p : Nat × Nat) (m : p ∈ allIssues g) : a < p.1 ∨ p.1+p.2 ≤ a := by
    obtain ⟨wave,_,l,_,m⟩ := (by simpa only [allIssues,List.mem_flatMap] using m : ∃ wave ∈ List.finRange 4, ∃ l ∈ List.finRange 64, p ∈ qaExpected g wave l)
    obtain ⟨addr,size⟩ := p; dsimp only at *
    by_cases ww : wave.val=0
    · by_cases ll : l.val=0 <;> simp [qaExpected,ww,ll] at m <;> unfold outByte at outside <;> omega
    · simp [qaExpected,ww] at m
  exact (List.mem_append.mp hp).elim (rowBound 0 p) (rowBound 1 p)

-- No assumption about a particular retirement order or what the opaque FP
-- values turn out to be. Exact multiplicities are kept (not just an address set).
theorem frozen_frame : (∀ g w, qaFrame g w) ∧
    (let issued := allIssues 0 ++ allIssues 1
     (∃ h, RocmLeanVerify.Memory.Completes issued h) ∧
     ∀ h, RocmLeanVerify.Memory.Completes issued h → ∀ a, ¬outByte a →
       ∀ order init w lane stamp b, RocmLeanVerify.Memory.ReadsByte order h init ⟨.global,a,w,lane,stamp⟩ 0 b ↔ init .global a = some b) :=
  ⟨fused_transfer,RocmLeanVerify.Memory.completes_exists _,fun _ retired _ out _ _ _ _ _ _ =>
    RocmLeanVerify.Memory.complete_frame retired (outside_issue out)⟩

theorem quiescent_frame (retired : RocmLeanVerify.Memory.Completes (allIssues 0 ++ allIssues 1) h)
    (outside : ¬outByte a) : RocmLeanVerify.Memory.FinalByte order h .global a initial v ↔ v=initial :=
  RocmLeanVerify.Memory.complete_final_frame retired (outside_issue outside)

-- The fast certificate actually follows instruction fetch through branches,
-- including skipped multiword instructions; no second numerical simulation.
theorem fused_fetch (g : Fin 2) (w : Fin 4) : ∃ fuel state events,
    execute qaArgs (image quantAdd) 256 fuel 256 (qaEntry g w) = .halted 0xf98 state events ∧
    ∀ l : Fin 64, (events.filterMap fun (f : Nat → Option Act) => match f l.val with
      | some (.vmStore _ _ n a) => some (a,n) | _ => none) = qaExpected g w l := by
  have cert := fused_transfer g w
  unfold qaFrame frameAt at cert
  cases eq : runRows false qaArgs 256 0 (qaEntry g w) quantAdd with
  | none => simp [eq] at cert
  | some result =>
    obtain ⟨pc,es,s⟩ := result
    simp only [eq,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at cert
    obtain ⟨⟨rfl,halt⟩,lanes⟩ := cert
    have well : quantAdd.all (fun r => !r.isEmpty) := by decide +kernel
    obtain ⟨fuel,ok⟩ := halted_fetch (fun r hr => by simpa using List.all_eq_true.mp well r hr) eq halt
    exact ⟨fuel,s,es,ok,fun l => lanes l ((by decide : ∀ x : Fin 64, x ∈ List.finRange 64) l)⟩

#print axioms fused_fetch
#print axioms frozen_frame
#print axioms quiescent_frame
#print axioms fused_transfer
#print axioms bf_checked
#print axioms bf_pending

#print axioms rms_checked
#print axioms quant_checked
end FrameTransfer
