import HoldoutWords
import RocmLeanVerify.Dispatch
import RocmLeanVerify.WaveStore
import AdamMath

open RocmLeanVerify.Dispatch RocmLeanVerify.WaveStore
namespace AdamInput

-- Host plan: two 1024-element blocks in shard zero, first block zero. User
-- buffers p/m/v/g have tags 0/1/2/3; scale is 4; kernarg and tables 9..16.
def immutable (base off : Nat) : Option Word :=
  match base,off with
  | 10,0 | 10,4 | 11,0 | 12,4 => some (.bits 0)
  | 12,0 => some (.bits 1025)
  | b,0 => (#[0,3,1,2][b-13]?).bind fun tag => if b≥13 then some (.lo tag 0) else none
  | b,4 => (#[0,3,1,2][b-13]?).bind fun tag => if b≥13 then some (.hi tag 0) else none
  | _,_ => none

def atBranch (words : List Nat) (pid : Fin 2) (t : Fin 256) :=
  let r : RocmLeanVerify.Dispatch.Regs := fun i =>
    if i < 16 then
      let base := if i < 2 then 9 else 10+(i-2)/2
      some (if i%2==0 then .lo base 0 else .hi base 0)
    else if i==16 then some (.bits pid.val) else if i==256 then some (.bits t.val) else none
  launch (64*(t.val/64)) immutable r words

private def pairs := [0,14,16,18,20,22,24,272,274,276]
private def masks := [8,6,4,2,10]

-- Affine in the lane number; this representation is *checked* against the
-- entry-to-branch evaluation for every lane below. No assumed compare results.
def initial (pid wave : Nat) : State :=
  let start := 1024*pid; let t := 64*wave
  let r : RocmLeanVerify.WaveStore.Regs := fun i => match i with
    | 0 => some (.pointer 9 0) | 14 => some (.pointer 2 0) | 16 => some (.pointer 3 0)
    | 18 => some (.number 1025) | 20 => some (.pointer 1 0) | 22 => some (.number start) | 24 => some (.pointer 0 0)
    | 272 => some (.number ⟨start+4*t,4⟩) | 274 => some (.number ⟨4*t,4⟩) | 276 => some (.number ⟨4*start+16*t,16⟩)
    | _ => if pairs.contains (i-1) && i%2==1 then some (.upper (i-1)) else none
  let tail := decide (1025 < start+1024)
  let m := fun i => if i==8 then some (if tail then 0 else 64) else do
    let k ← ([(6,0),(4,1),(2,2),(10,3)] : List (Nat × Nat)).lookup i
    return min 64 ((1025-(start+4*t+k)+3)/4)
  ⟨r,m,64,tail,[],[]⟩

private def facts (r : RocmLeanVerify.Dispatch.Regs) := (pairs.map (wide r), (106::masks).map r)
private def denote (s : State) (lane : Nat) :=
  (pairs.map (fun i => do
    guard (s.r (i+1) == some (Cell.upper i))
    match ← s.r i with
    | .number a => return Word.bits (a.atLane lane)
    | .pointer b a => return Word.lo b (a.atLane lane)
    | _ => none), some (Word.predicate s.vccNZ) :: masks.map fun i => (s.m i).map fun c => Word.predicate (lane<c))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem setup : ∀ p : Fin 2, ∀ t : Fin 256,
    (atBranch adamSetup p t).map facts = some (denote (initial p (t.val/64)) (t.val%64)) := by
  have piece (p : Fin 2) (w : Fin 4) : ∀ l : Fin 64,
      (atBranch adamSetup p ⟨64*w.val+l.val,by omega⟩).map facts = some (denote (initial p w) l.val) := by
    have hp : p=0 ∨ p=1 := by omega
    have hw : w=0 ∨ w=1 ∨ w=2 ∨ w=3 := by omega
    rcases hp with h|h <;> subst p <;> rcases hw with h|h|h|h <;> subst w <;> decide +kernel
  intro p t
  let w : Fin 4 := ⟨t.val/64,by omega⟩; let l : Fin 64 := ⟨t.val%64,by omega⟩
  have idT : (⟨64*w.val+l.val,by omega⟩ : Fin 256) = t := Fin.ext (by dsimp [w,l]; omega)
  simpa only [idT] using piece p w l

private def loadMem (last : Nat) : Memory := fun b a => do
  if b < 4 then
    guard (a.bias%4==0 && a.stride%4==0 && a.atLane last < 4100); return .input b a
  guard (a.stride==0)
  match b,a.bias with
  | 9,56 => return .pointer 4 0 | 9,60 => return .highPtr 4 0
  | 9,i => guard (i%4==0 && 68≤i && i≤88); return .input 9 i
  | 4,0 => return .input 4 0
  | _,_ => none

-- The arithmetic block contains no memory operations. Only unchanged address
-- words and saved masks may be forwarded. s[0:1] is reset by s_mov_b64 -1.
private def savedR := [14,15,20,21,22,23,24,25,272,273,274,275,276,277]
private def savedM := [2,4,6,8,10]
theorem preserved : AdamMath.outputs.map (fun r =>
    (savedR ++ savedM.flatMap (fun i => [i,i+1])).all (fun i => r i == .live i) &&
    r 0 == .opaqueAt 0x2314 && r 1 == .opaqueAt 0x2315) = some true ∧
    adamMath[(0x2314-0x1d84)/4]? = some 0xbe8001c1 := by decide +kernel

structure Effects where
  reads : List Access
  values : List (Option Cell)
  params : List (Option Cell)
  writes : List Access
  deriving DecidableEq, Repr

-- Split only where the final block has a partially enabled wave. Every lane
-- in [first,last] must agree about EXEC at each PC or walk returns none.
def flow (pid wave : Nat) (first last : Fin 64) := do
  let (reads,s) ← walk adamLoads.toArray first last (some (loadMem last)) 160 0 (initial pid wave)
  guard (s.exec==64)
  let regs : RocmLeanVerify.WaveStore.Regs := fun i => if 256≤i && i<268 then some (.payload (i-256)) else if savedR.contains i then s.r i else none
  let m := fun i => if i==0 then some 64 else if savedM.contains i then s.m i else none
  let (writes,_) ← walk adamStores.toArray first last none 110 0 ⟨regs,m,64,false,[],[]⟩
  return Effects.mk reads ((List.range 16).map fun d => s.r (256+d)) ([16,18,26,27,28,29,30,31].map s.r) writes

def expected (pid wave first : Nat) :=
  let off := fun j => (⟨4096*pid+1024*wave+4*j,16⟩ : Aff)
  let valid := fun j => (off j).atLane first < 4100
  let accesses := fun (order : List (Nat × Nat)) => order.flatMap fun (b,d) =>
    (List.range 4).filterMap fun j => if valid j then some (b,off j,d+j) else none
  let data := (List.range 16).map fun d =>
    some (if valid (d%4) then Cell.input (#[0,3,1,2][d/4]!) (off (d%4)) else .number 0)
  Effects.mk (accesses [(0,0),(3,4),(1,8),(2,12)]) data
    [some (.input 9 68),some (.input 9 76),some (.input 9 84),some (.input 9 88),
     some (.input 9 72),some (.input 4 0),some (.input 9 80),some (.number 0x0f800000)] (accesses [(0,0),(1,8),(2,4)])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem dispatch : ∀ p : Fin 2, ∀ w : Fin 4, ∀ hi : Bool,
    let first : Fin 64 := if hi then 1 else 0; let last : Fin 64 := if hi then 63 else 0
    flow p w first last = some (expected p w first) := by decide +kernel

-- Strict vs non-strict comparison on the second scalar dword of the last block.
theorem tail_control :
    (atBranch (adamSetup.set ((0x1afc-0x1a00)/4) 0xd0e60004) 1 0 >>= (· 4)) = some (.predicate true) ∧
    (atBranch adamSetup 1 0 >>= (· 4)) = some (.predicate false) := by decide +kernel

end AdamInput
