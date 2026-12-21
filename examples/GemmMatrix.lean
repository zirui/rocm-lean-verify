import GemmBackedge
import TailWords
import RocmLeanVerify.Packets
import RocmLeanVerify.GridDot
import WarExitWords

open RocmLeanVerify.VMWindow
namespace GemmMatrix

-- 64 row/column microtiles per wave. Four inner 16x16 fragment rows/cols,
-- two outer halves. The second B/A register banks alternate by outer half.
def operation (i : Nat) : MatrixOp :=
  let row := (i/32)*4 + i/4%4; let col := (i/16%2)*4 + i%4
  ⟨4*i,4*i,128+8*row,192+8*col,112+row,120+col⟩

def phases (rows : List (List Nat)) := (rows.filter fun row => row.head? == some 0xd3ac0000).mapM matrixOp

set_option maxRecDepth 4096 in
theorem bindings :
    let tile := (List.range 64).map operation
    phases loopCode = some tile ∧ phases guardedWords = some tile ∧
    phases (exitWords++tailWords) = some (tile++tile++tile) ∧
    phases warExitWords = some (tile++tile++tile) := by decide +kernel

-- The two-word literal addition after the count increment writes a different
-- SGPR. The following compare is the last SCC writer before the real backedge.
def latch (g : Bool) (w i n : Nat) : Option Bool := do
  let body := GemmBackedge.code g
  let r := fun j => if j==36 then some (n,n) else if j==41 then some (i,i) else GemmBackedge.inputs w (i%2) j
  let (_,out) ← replay 0 r body
  guard ((body.reverse.drop 1).take 2 == [[0xbf8a0000],[0xbf0b2924]])
  guard (out 36 == some (n,n) && out 41 == some (i+1,i+1))
  return i+1 < n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem backedges : ∀ g : Bool, ∀ w : Fin 4, ∀ n ∈ [1,2,5], ∀ i : Fin n,
    latch g w i.val n = some (decide (i.val+1 < n)) := by
  intro g w n h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> revert g w <;> decide +kernel

-- Inverse of the two independent swizzles used on ingress and gather. The
-- DS consumer sees consecutive logical chunks of 16 bytes, not 32 adjacent
-- bytes per lane: the second b128 is four chunks further along K.
def slot (lane half : Nat) := 128*(lane%16)+16*((lane/16+4*half) ^^^ ((lane%16)/2))

def producer (addr : Nat) :=
  let row := addr/128; let col := (addr/16%8) ^^^ (row/2)
  (row,16*col+addr%16)

theorem fragment : ∀ lane : Fin 64, ∀ j : Fin 32,
    let a := slot lane (j.val/16)+j.val%16
    a < 2048 ∧ producer a = (lane.val%16,16*(lane.val/16+4*(j.val/16))+j.val%16) := by decide +kernel

-- A complete 16-row LDS data subtile has two contiguous 1 KiB fills.
-- Invert the *physical fill lane*, not the MFMA lane, before interpreting
-- its global VADDR. One identity covers every row origin, K and epoch.
def packetIndex (h p : Nat) :=
  let row := 8*h+p/8
  (row,16*((p%8) ^^^ (row/2)))

private theorem packet_indices : ∀ l : Fin 64, ∀ j : Fin 32,
    let addr := slot l (j.val/16)+j.val%16
    let (r,d) := packetIndex (addr/1024) (addr/16%64)
    addr<2048 ∧ r=l.val%16 ∧ d+addr%16=16*(l.val/16+4*(j.val/16))+j.val%16 := by decide +kernel

theorem packet_to_operand (origin k epoch : Nat) (l : Fin 64) (j : Fin 32) :
    let addr := slot l (j.val/16)+j.val%16
    let (r,d) := packetIndex (addr/1024) (addr/16%64)
    (origin+r)*k+128*epoch+d+addr%16 = (origin+l.val%16)*k+128*epoch+16*(l.val/16+4*(j.val/16))+j.val%16 := by
  obtain ⟨_,row,depth⟩ := packet_indices l j
  dsimp only [packetIndex]; rw [row] at depth ⊢; omega

-- CDNA4 FP8 layout: an item at K=k is read from a different source lane
-- than its scale when k crosses a 16-byte (rather than 32-byte) boundary.
def element (axis k : Nat) :=
  let lane := axis+16*(k%64/16)
  producer (slot lane (k/64)+k%16)

theorem axes : ∀ a : Fin 16, ∀ k : Fin 128, element a k = (a.val,k.val) ∧
    (a.val+16*(k.val/32))%16 = a.val ∧ (a.val+16*(k.val/32))/16 = k.val/32 := by decide +kernel

-- Row-major output coordinates independently invert wave, four-word AGPR
-- group and destination lane. Edge tiles use the same coordinate plus a mask.
def output (w lane acc : Nat) :=
  let i := acc/4
  (128*(i/32)+64*(w/2)+16*(i/4%4)+4*(lane/16)+acc%4,
   128*(i/16%2)+64*(w%2)+16*(i%4)+lane%16)

private theorem unpack : ∀ a b : Fin 2, ∀ tr tc z : Fin 4,
    let acc := 128*a.val+64*b.val+16*tr.val+4*tc.val+z.val
    acc < 256 ∧ acc/4/32 = a.val ∧ acc/4/16%2 = b.val ∧ acc/4/4%4 = tr.val ∧
      acc/4%4 = tc.val ∧ acc%4 = z.val := by decide +kernel

theorem unique_output (row col : Fin 256) :
    let w := 2*(row.val/64%2)+col.val/64%2
    let lane := 16*(row.val/4%4)+col.val%16
    let acc := 128*(row.val/128)+64*(col.val/128)+16*(row.val/16%4)+4*(col.val/16%4)+row.val%4
    w < 4 ∧ lane < 64 ∧ acc < 256 ∧ output w lane acc = (row.val,col.val) := by
  have hr := row.isLt; have hc := col.isLt
  obtain ⟨bound,h1,h2,h3,h4,h5⟩ := unpack ⟨row.val/128,by omega⟩ ⟨col.val/128,by omega⟩
    ⟨row.val/16%4,by omega⟩ ⟨col.val/16%4,by omega⟩ ⟨row.val%4,by omega⟩
  simp only [output,h1,h2,h3,h4,h5,Prod.mk.injEq]
  exact ⟨by omega,by omega,bound,by omega,by omega⟩

private def base (reg first : Nat) := 128*((reg-first)/32)+16*((reg-first)/8%4)

private theorem bases : ∀ i : Fin 64,
    base (operation i).a 128 = 128*(i.val/32)+16*(i.val/4%4) ∧
    base (operation i).b 192 = 128*(i.val/16%2)+16*(i.val%4) := by decide +kernel

-- Project the operand bytes to signed coefficients on a common 1/8 grid.
-- Unit E8M0 scales. This theorem assumes the selected fragments have been
-- delivered; the LDS ordering claim is separate, especially in the prologue.
def term (op : MatrixOp) (A B : Nat → Nat → Int) (w lane z k : Nat) :=
  let a := element (4*(lane/16)+z) (k%128); let b := element (lane%16) (k%128)
  A (base op.a 128+64*(w/2)+a.1) (128*(k/128)+a.2) * B (base op.b 192+64*(w%2)+b.1) (128*(k/128)+b.2)

theorem routed (w : Fin 4) (lane : Fin 64) (z : Fin 4) (i : Fin 64) (k : Nat) (A B : Nat → Nat → Int) :
    let pos := output w lane (4*i.val+z.val)
    term (operation i) A B w lane z k = A pos.1 k * B pos.2 k := by
  have ha := (axes ⟨4*(lane.val/16)+z.val,by have := lane.isLt; have := z.isLt; omega⟩ ⟨k%128,by omega⟩).1
  have hb := (axes ⟨lane.val%16,by omega⟩ ⟨k%128,by omega⟩).1
  simp only [term,output,ha,hb,(bases i).1,(bases i).2]
  congr 2 <;> (have := z.isLt; omega)

open RocmLeanVerify in
theorem dot_error (A B : Nat → Nat → Int) (ha : ∀ r k, (A r k).natAbs ≤ 16) (hb : ∀ c k, (B c k).natAbs ≤ 16)
    (K : Nat) (hk : K ≤ 1024) (w : Fin 4) (lane : Fin 64) (z : Fin 4) (i : Fin 64) :
    let pos := output w lane (4*i.val+z.val)
    let ref := ((List.range K).map fun k => A pos.1 k * B pos.2 k).sum
    let fp := GridDot.accum 143 ((List.range K).map (term (operation i) A B w lane z))
    fp = ref*(2^143:Nat) ∧ ∃ h, Rounding.halfMagnitude (Rounding.pack (if fp<0 then 1 else 0) fp.natAbs) = some h ∧
      2*fp.natAbs ≤ 2*h+2^(Rounding.shift fp.natAbs) ∧ 2*h ≤ 2*fp.natAbs+2^(Rounding.shift fp.natAbs) := by
  let pos := output w lane (4*i.val+z.val)
  let f := fun k => A pos.1 k * B pos.2 k
  have mass (ks : List Nat) : ((ks.map f).map Int.natAbs).sum ≤ ks.length*256 := by
    induction ks with
    | nil => exact Nat.le_refl 0
    | cons k ks ih =>
      have h := Nat.mul_le_mul (ha pos.1 k) (hb pos.2 k)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul, Nat.one_mul]
      change (A pos.1 k*B pos.2 k).natAbs+_ ≤ _; rw [Int.natAbs_mul]; omega
  have hs := mass (List.range K); rw [List.length_range] at hs
  have mapEq : term (operation i) A B w lane z = f := funext fun k => routed w lane z i k A B
  simp only [mapEq]; rw [GridDot.exact_sum 143 _ (by omega)]
  refine ⟨rfl,Rounding.conversion _ _ ?_⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (GridDot.sum_le _) hs))
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 256 hk)) (by decide))

-- Byte-level domain: no NaNs/infinities, and no rounding an input *onto*
-- the grid to make the theorem pass. Rejection of either operand is unknown.
def coeff (x : BitVec 8) := (RocmLeanVerify.GridDot.eighth x).getD 0

open RocmLeanVerify in
private theorem accepted (x : BitVec 8) (h : (GridDot.eighth x).isSome) :
    GridDot.bf8 x = some (coeff x*8192) ∧ (coeff x).natAbs ≤ 16 := by
  have ok := GridDot.bf8_domain x.toFin
  change (GridDot.eighth x).all _ = true at ok
  cases e : GridDot.eighth x with
  | none => simp [e] at h
  | some c => simpa [coeff,e] using ok

open RocmLeanVerify in
theorem fp8_dot (A B : Nat → Nat → BitVec 8) (ha : ∀ r k, (GridDot.eighth (A r k)).isSome)
    (hb : ∀ c k, (GridDot.eighth (B c k)).isSome) (K : Nat) (hk : K ≤ 1024)
    (w : Fin 4) (lane : Fin 64) (z : Fin 4) (i : Fin 64) :
    let a := fun r k => coeff (A r k); let b := fun c k => coeff (B c k)
    let pos := output w lane (4*i.val+z.val); let fp := GridDot.accum 143 ((List.range K).map (term (operation i) a b w lane z))
    fp = ((List.range K).map fun k => a pos.1 k * b pos.2 k).sum*(2^143:Nat) ∧
    ∃ half, Rounding.halfMagnitude (Rounding.pack (if fp<0 then 1 else 0) fp.natAbs) = some half ∧
      2*fp.natAbs ≤ 2*half+2^(Rounding.shift fp.natAbs) ∧ 2*half ≤ 2*fp.natAbs+2^(Rounding.shift fp.natAbs) :=
  dot_error _ _ (fun r k => (accepted _ (ha r k)).2) (fun c k => (accepted _ (hb c k)).2) K hk w lane z i

-- Change only the second VGPR span, not its scale or accumulator. This now
-- takes B from the next 16-column fragment for exactly the first microtile.
theorem wrong_column : matrixOp [0xd3ac0000,0x0002f170,0xd3ad8900,0x24039180] =
    some {operation 0 with b := 200} ∧ (operation 0).b = 192 ∧
    phases (loopCode.set 4 [0xd3ac0000,0x0002f170,0xd3ad8900,0x24039180]) =
      some (((List.range 64).map operation).set 0 {operation 0 with b := 200}) := by decide +kernel

-- Exit1 refills only B-upper and A-upper. After the final zero wait there
-- are no more VM issues; the last two MFMA phases do not even prefetch LDS.
private def exitPlan (g : Bool) (w p : Nat) := Id.run do
  let pass := fun slot => GemmBackedge.expected w slot
  let reads := fun slot ph => (((pass slot).reads.drop (12*ph)).take 12).map fun (a,b) => Event.read 0 a b
  let writes := fun slot ph => (((pass slot).writes.drop (6*ph)).take 6).map fun (a,b) => Event.write 0 a b
  let meet := (if g then [Event.drainDS] else []) ++ [.meet]
  return reads p 0 ++ meet ++ writes p 0 ++ reads p 1 ++ meet ++ writes p 1 ++ reads p 2 ++ reads p 3 ++
    [.waitVM 6,.meet] ++ reads (1-p) 0 ++ reads (1-p) 1 ++ [.waitVM 0,.meet] ++
    reads (1-p) 2 ++ reads (1-p) 3 ++ reads p 0 ++ reads p 1

private def withoutPC : Event → Event
  | .read _ l h => .read 0 l h | .write _ l h => .write 0 l h | e => e

private def exits (g : Bool) := if g then warExitWords else exitWords++tailWords

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_exits : ∀ g : Bool, ∀ w : Fin 4, ∀ p : Fin 2,
    (do let (_,r) ← replay 0 (GemmBackedge.inputs w p) (GemmBackedge.code g)
        let (es,_) ← replay 0 r (exits g); return es.map withoutPC) = some (exitPlan g w (1-p.val)) := by decide +kernel

-- K=384 takes the branch directly to the *second* instruction of exit1,
-- with cur=0. It has no main-loop backedge to supply its preconditions.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem direct_exit : ∀ g : Bool, ∀ w : Fin 4,
    (replay 0 (GemmBackedge.inputs w 0) ((exits g).drop 1)).map (fun (es,_) => es.map withoutPC) =
      some (exitPlan g w 0) := by decide +kernel

private def sync : Event → RocmLeanVerify.Event Bool
  | .write .. => .issue true | .read .. => .issue false | .drainDS => .waitZero false
  | .waitVM 0 => .waitZero true | .waitVM _ => .other | .meet => .barrier

private def exitProtocol := (exitPlan true 0 0).map sync

theorem protocol_uniform : ∀ w : Fin 4, ∀ p : Fin 2, (exitPlan true w p).map sync = exitProtocol := by decide +kernel

theorem exit_war (e : RocmLeanVerify.Execution (Fin 4) exitProtocol) (w v : Fin 4) (ph : Fin 2)
    (r : Fin 12) (s : Fin 6) : e.complete w (20*ph.val+r.val) < e.issue v (20*ph.val+14+s.val) := by
  have h : ∀ p : Fin 2, ∀ i : Fin 12, RocmLeanVerify.Published exitProtocol (20*p.val+i.val) (20*p.val+14) := by decide +kernel
  have early := RocmLeanVerify.published_before_consume e (h ph r) w v
  by_cases zero : s.val=0
  · simpa [zero] using early
  · have len : exitProtocol.length = 140 := by decide +kernel
    have valid : 20*ph.val+14+s.val < exitProtocol.length := by have := ph.isLt; have := s.isLt; omega
    exact Nat.lt_trans early (Nat.lt_of_le_of_lt (e.issue_return v _ (by omega)) (e.in_wave v _ _ (by omega) valid))

-- The recompiled ready ELF is byte-identical across the exit except for
-- these ten new LGKM waits. Indices refer to the pre-insertion stream.
def readyExitWith (waitWord : Nat) := warExitWords.zipIdx.flatMap fun (r,i) =>
  (if [124,160,198,234,272,307,338,366,394,410].contains i then [[waitWord]] else []) ++ [r]

def readyExit := readyExitWith 0xbf8cc07f

set_option maxRecDepth 8192 in
theorem exit_pending : pendingAtUse 0 0 warExitWords = some (some (476,
    span 128 8 ||| span 192 8 ||| span 112 1 ||| span 120 1)) := by decide +kernel

set_option maxRecDepth 8192 in
theorem exit_ready : pendingAtUse 0 0 readyExit = some none ∧
    pendingAtUse 0 0 (readyExit.drop 1) = some none ∧
    phases readyExit = phases warExitWords := by decide +kernel

end GemmMatrix
