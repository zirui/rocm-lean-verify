import LoopWords
import WarWords
import ExitWords
import RocmLeanVerify
import RocmLeanVerify.VMWindow

open RocmLeanVerify.VMWindow
namespace GemmBackedge

-- Reviewed main-loop live-ins. v4/v5 range over aligned data offsets in a
-- 2 KiB subtile; v7 over scale dwords. The projection includes gaps safely.
def live (w cur : Nat) : List (Nat × Bounds) :=
  let val := fun (r x : Nat) => (r,(x,x))
  [val 25 cur, val 26 (1-cur), val 27 (256*w), val 28 (2048*w),
   val 258 (w/2), val 262 (w%2), val 270 (2+w%2), val 268 (8192*(w/2)),
   val 269 (1024*(w/2)), val 267 (1024*(w%2)), (260,0,2032), (261,0,2032), (263,0,252)]

def inputs (w cur : Nat) : Regs := fun r => (live w cur).lookup r

structure Pass where
  writes : List (Nat × Nat) -- chronological, half-open byte intervals
  reads : List (Nat × Nat)
  cap : Nat
  deriving DecidableEq, Repr

private def summary (es : List Event) : Option Pass := do
  let .meet :: .waitVM cap :: earlier := es.reverse | none
  guard (earlier.all fun e => match e with | .waitVM _ => false | _ => true)
  return ⟨es.filterMap (fun e => match e with | .write _ l h => some (l,h) | _ => none),
    es.filterMap (fun e => match e with | .read _ l h => some (l,h) | _ => none),cap⟩

def project (code : List (List Nat)) (w cur : Nat) : Option Pass := do
  guard ((code.getLast? >>= List.head?).map (· /65536) == some 0xbf84)
  let (es,r) ← replay 0 (inputs w cur) code
  guard ((live w (1-cur)).all fun (i,a) => r i == some a)
  summary es

-- Independent A/B data and scale layout, in bytes, from the four source phases:
-- B-upper(cur), A-upper(cur), A-lower(next), B-lower(next).
def expected (w cur : Nat) : Pass :=
  let phases := [(1,cur,1),(0,cur,1),(0,1-cur,0),(1,1-cur,0)].map fun (b,slot,half) =>
    (65536*b+32768*slot+16384*half, 131072+8192*b+4096*slot+2048*half, if b == 1 then w%2 else w/2)
  let span := fun a n : Nat => (a,a+n)
  let puts := phases.flatMap fun (d,s,_) =>
    ((List.range 4).map fun i => span (d+8192*(i/2)+2048*w+1024*(i%2)) 1024) ++
    ((List.range 2).map fun i => span (s+1024*i+256*w) 256)
  let gets := phases.flatMap fun (d,s,tile) =>
    ((List.range 8).map fun i => span (d+8192*tile+2048*(i/2)) 2048) ++
    ((List.range 4).map fun i => span (s+1024*tile+256*i) 256)
  ⟨puts,gets,12⟩

def code (guarded : Bool) := if guarded then guardedWords else loopCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bound : ∀ g : Bool, ∀ w : Fin 4, ∀ p : Fin 2, project (code g) w p = some (expected w p) := by decide +kernel

def apart (a b : Nat × Nat) := a.2 ≤ b.1 || b.2 ≤ a.1

set_option maxHeartbeats 3000000 in
theorem separated : ∀ w v : Fin 4, ∀ p : Fin 2,
    let prev := expected w p
    prev.writes.length = 24 ∧ prev.reads.length = 48 ∧
    (suffix prev.writes prev.cap).all (fun a => (expected v (1-p.val)).reads.all (apart a)) = true := by decide +kernel

/-- Prior in-flight VM issues need not be empty. At the backedge every write
that could remain at wait return misses every next-round DS read, on any peer. -/
theorem backedge (g : Bool) (w v : Fin 4) (p : Fin 2) (prior : List (Nat × Nat)) (retired : Nat)
    (prev next : Pass) (hw : project (code g) w p = some prev)
    (hr : project (code g) v (1-p.val) = some next)
    (waited : (prior ++ prev.writes).length-retired ≤ prev.cap)
    (ha : a ∈ (prior ++ prev.writes).drop retired) (hb : b ∈ next.reads) : apart a b = true := by
  let q : Fin 2 := ⟨1-p.val, by omega⟩
  rw [bound g w p] at hw; cases hw
  change project (code g) v q = _ at hr; rw [bound g v q] at hr; cases hr
  obtain ⟨count,_,ok⟩ := separated w v p
  have mem := pending_subset _ _ _ waited _ ha
  rw [forget_prior _ _ (show (expected w p).cap ≤ _ by change 12 ≤ _; omega)] at mem
  exact List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) _ hb

-- Same-round VM writes and DS reads in different phases cannot alias. The
-- same-phase pairs are exactly where the guarded build needs its WAR order.
set_option maxHeartbeats 3000000 in
theorem cross_phase : ∀ w v : Fin 4, ∀ p : Fin 2,
    let wr := (expected w p).writes; let rd := (expected v p).reads
    (wr ++ rd).all (fun (l,h) => l < h && h ≤ min loopLdsBytes guardedLdsBytes) = true ∧
    wr.zipIdx.all (fun (x,i) => rd.zipIdx.all fun (y,j) => i/6 == j/12 || apart x y) = true := by decide +kernel

-- Take the last execution of the main body, then fall through with that very
-- register state (no epilogue live-ins). Stop after vmcnt(0) and its barrier.
def exitTrace (w p : Nat) : Option (Pass × Pass) := do
  let (_,r) ← replay 0 (inputs w p) loopCode
  let (es,_) ← replay 0 r exitWords
  let first := es.takeWhile (fun e => e != Event.waitVM 6)
  let .waitVM 6 :: .meet :: rest := es.drop first.length | none
  return (← summary (first ++ [.waitVM 6,.meet]), ← summary rest)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exit_bound : ∀ w : Fin 4, ∀ p : Fin 2,
    let a := expected w (1-p.val); let b := expected w p
    exitTrace w p = some (⟨a.writes.take 12,a.reads,6⟩, ⟨[],b.reads.take 24,0⟩) := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem exit_separated : ∀ w v : Fin 4, ∀ p : Fin 2,
    let a := expected w (1-p.val); let b := expected v p
    (suffix (a.writes.take 12) 6).all (fun x => (b.reads.take 24).all (apart x)) = true := by decide +kernel

def protocol (g : Bool) : List (RocmLeanVerify.Event Bool) :=
  let phase := List.replicate 12 (.issue false) ++ (if g then [.waitZero false] else []) ++
    [.barrier] ++ List.replicate 6 (.issue true)
  (List.replicate 4 phase).flatten ++ [.other,.barrier]

private def sync : Event → RocmLeanVerify.Event Bool
  | .read .. => .issue false | .write .. => .issue true | .drainDS => .waitZero false
  | .waitVM 0 => .waitZero true | .waitVM _ => .other | .meet => .barrier

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem trace_bound : ∀ g : Bool, ∀ w : Fin 4, ∀ p : Fin 2,
    (replay 0 (inputs w p) (code g)).map (fun (es,_) => es.map sync) = some (protocol g) := by decide +kernel

-- The original has a rendezvous but not a DS drain. The first producer's
-- interval overlaps the peer reader's envelope; disjointness cannot replace order.
theorem original_gap : ¬ RocmLeanVerify.Published (protocol false) 0 13 ∧
    (expected 0 0).writes[0]? = some (81920,82944) ∧ (expected 2 0).reads[0]? = some (81920,83968) := by decide +kernel

theorem guarded_war (e : RocmLeanVerify.Execution (Fin 4) (protocol true)) (w v phase : Fin 4)
    (read : Fin 12) (put : Fin 6) : e.complete w (20*phase.val+read.val) < e.issue v (20*phase.val+14+put.val) := by
  have h : ∀ p : Fin 4, ∀ r : Fin 12, RocmLeanVerify.Published (protocol true) (20*p.val+r.val) (20*p.val+14) := by decide +kernel
  have before := RocmLeanVerify.published_before_consume e (h phase read) w v
  by_cases z : put.val = 0
  · simpa [z] using before
  · have len : (protocol true).length = 82 := by decide
    have b : 20*phase.val+14+put.val < (protocol true).length := by have := phase.isLt; have := put.isLt; omega
    exact Nat.lt_trans before (Nat.lt_of_le_of_lt (e.issue_return v _ (by omega)) (e.in_wave v _ _ (by omega) b))

-- Replacing just one M0-base literal in the actual ELF aliases a pending
-- wave-0 write with a following wave-1 read. A possible alias is not a timing witness.
set_option maxRecDepth 8192 in
theorem misroute :
    let bad := loopCode.set 138 [0x8741ff2e,0x4000]
    (project bad 0 0 >>= fun x => (suffix x.writes x.cap)[2]?) = some (49152,50176) ∧
    (project bad 1 1 >>= fun x => x.reads[12]?) = some (49152,51200) := by decide +kernel

end GemmBackedge
