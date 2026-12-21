import PrologueWords
import SafePrologue
import RocmLeanVerify.Ingress
import GemmMatrix

open RocmLeanVerify.Ingress
namespace GemmLaunch

-- Descriptor-bound full wave64; only documented kernarg fields which affect
-- the address/control projection are supplied. Other words remain unknown.
def waveRun (m n k bx by_ wave : Nat) (safe : Bool) :=
  let args := fun i => match i with
    | 40 => some m | 44 => some n | 48 => some k
    | 56 => some ((m+255)/256) | 60 => some ((n+255)/256) | _ => none
  let regs := fun i => match i with | 2 => some bx | 3 => some by_ | _ => none
  let vec := fun i lane => if i==0 then some (64*wave+lane) else none
  run args 0 0 {r := regs, v := vec} (if safe then safePrologue else prologueWords)

def launch (m n k bx by_ wave lane : Nat) (safe := false) : Option (Nat × List Act × RF) := do
  let (next,es,s) ← waveRun m n k bx by_ wave safe
  return (next,← es.mapM (fun (f : Nat → Option Act) => f lane),fun i => if i≥256 then s.v (i-256) lane else s.r i)

def prologueTrace (es : List Act) := es.filterMap fun e => match e with
  | .fill .. => some (RocmLeanVerify.Event.issue true) | .read .. => some (.issue false)
  | .vm0 => some (.waitZero true) | .lg0 => some (.waitZero false) | .barrier => some .barrier | _ => none

def expectedTrace : List (RocmLeanVerify.Event Bool) :=
  [.waitZero false,.waitZero false] ++ List.replicate 48 (.issue true) ++ [.waitZero true,.barrier] ++
  List.replicate 24 (.issue false) ++ List.replicate 12 (.issue true) ++ [.waitZero false]

-- Data and widened scale layouts are independent of the candidate's M0 and
-- SOFFSET values. The second packet is eight input rows further along.
def expectedFills (k w lane : Nat) := Id.run do
  let data := fun (b tile subtile h : Nat) =>
    let row := 8*h+lane/8; let chunk := (lane%8) ^^^ (row/2)
    let m0 := 65536*b+32768*(tile%2)+8192*subtile+2048*w+1024*h
    (16,m0,8*b,some ((64*subtile+16*w+row)*k+tile*128+16*chunk))
  let sc := fun (b tile subtile : Nat) =>
    let m0 := 131072+8192*b+4096*(tile%2)+1024*subtile+256*w
    (4,m0,4+8*b,some ((4*subtile+w)*64*((k+31)/32)+256*tile+4*lane))
  let initial := [0,1].flatMap fun t =>
    ([0,1].flatMap fun b => (List.range 8).map fun j => data b t (j/2) (j%2)) ++
    ([0,1].flatMap fun b => (List.range 4).map fun j => sc b t j)
  let refill := [0,1].flatMap fun b =>
    ((List.range 4).map (fun j => data b 2 (j/2) (j%2))) ++ ((List.range 2).map (sc b 2))
  return initial ++ refill

def fills (es : List Act) := es.filterMap fun e => match e with
  | .fill _ bytes a b off _ => some (bytes,a,b,off) | _ => none

def safeTrace := expectedTrace.take 76 ++ [.waitZero false,.barrier] ++ expectedTrace.drop 76

def startupCheck (safe : Bool) (m k bx by_ w : Nat) := do
  let (next,stream,st) ← waveRun m m k bx by_ w safe
  let es ← stream.mapM (fun (f : Nat → Option Act) => f 0)
  let regs := fun lane i => if i≥256 then st.v (i-256) lane else st.r i
  let s := regs 0
  let starts := es.filterMap fun e : Act => match e with | .read pc _ _ a => some (pc,a) | _ => none
  let epochs := k/128-3
  guard (fills es == expectedFills k w 0 && prologueTrace es == (if safe then safeTrace else expectedTrace) &&
    (es.filterMap fun e => match e with | Act.zero d => some d | _ => none) == List.range 256 &&
    starts.head? == some (0x1044,8192*(w/2)) && s 36 == some epochs &&
    (List.range 64).all (fun lane =>
      st.v 4 lane == some (GemmMatrix.slot lane 0) && st.v 5 lane == some (GemmMatrix.slot lane 1) &&
      st.v 7 lane == some (4*lane) && (GemmBackedge.live w 0).all (fun (i,l,h) => (regs lane i).any fun x => l ≤ x && x ≤ h)) &&
    (epochs==0 || s 41 == some 0) && next == (if safe then (if epochs==0 then 0x1b7c else 0x12f4) else (if epochs==0 then 0x1b64 else 0x12ec)))
  return ()

theorem exposed : ∃ e : RocmLeanVerify.Execution (Fin 4) expectedTrace,
    e.complete 0 76 < e.issue 1 52 := by
  apply RocmLeanVerify.overtake (fun w : Fin 4 => w==1) 0 1 (by decide) (by decide) (by decide)
  decide +kernel

private def traffic (es : List Act) := es.filter fun e => match e with | .zero .. | .first .. => false | _ => true

-- One full-tile and one partial boundary workgroup. Even if every operation
-- retires immediately, the two waves need not leave the initial barrier together.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem operands : ∀ side ∈ [256,272],
    let block := side/272
    (launch side side 384 block block 0 0).map (fun (_,es,_) => ((traffic es)[76]?,prologueTrace es)) =
      some (some (.fill 0x1174 16 0 0 (some 256)),expectedTrace) ∧
    (launch side side 384 block block 1 0).map (fun (_,es,_) => ((traffic es)[52]?,prologueTrace es)) =
      some (some (.read 0x1044 16 128 0),expectedTrace) := by
  intro side hs; simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> decide +kernel

end GemmLaunch
