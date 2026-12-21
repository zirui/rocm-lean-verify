import StoreWords
import GemmMatrix
import RocmLeanVerify.MatrixStore

open RocmLeanVerify.MatrixStore
namespace GemmOutput

-- Post-MFMA live-ins; C is the symbolic origin, not a test allocation.
-- v0 is localX; v1/v3/v10/v11 retain wave/lane/column/wave-column*1024.
def live (m n bx by_ wave : Nat) : Regs :=
  let numbers := [(16,256*by_),(17,0),(20,n-256*by_),(21,m-256*bx),(22,256*bx),(23,0),(48,m),(49,n),
                  (257,wave),(267,1024*(wave%2))]
  let r := numbers.foldl (fun r (d,x) => put r d (.num ⟨x,0,0,0⟩)) empty
  let r := put (put r 18 (.ptr ⟨0,0,0,0⟩)) 19 (.high ⟨0,0,0,0⟩)
  put (put (put r 256 (.num ⟨64*wave,16,1,0⟩)) 259 (.num ⟨0,16,1,0⟩)) 266 (.num ⟨0,0,1,0⟩)

-- The expected affine address comes from the independent inverse layout,
-- not the destination-address instructions. Each retained store must belong
-- to the same AGPR after conversion; there are no extra memory operations.
def target (m n bx by_ wave acc : Nat) : Option Plane :=
  let pos := GemmMatrix.output wave 0 acc
  let row := 256*bx+pos.1; let col := 256*by_+pos.2
  if row<m ∧ col<n then some ⟨2*(row*n+col),8*n,2,0⟩ else none

def expected (m n bx by_ wave : Nat) := (List.range 256).filterMap fun i =>
  (target m n bx by_ wave i).map (i,·)

def observed (m n bx by_ wave : Nat) := stores (live m n bx by_ wave) storeBlocks

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private theorem waves (p : Fin 4 → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3) (w : Fin 4) : p w := by
  rcases w with ⟨i,h⟩
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> first | exact a | exact b | exact c | exact d

theorem fullTile : ∀ w : Fin 4, observed 256 256 0 0 w = some (expected 256 256 0 0 w) := by
  apply waves; all_goals decide +kernel

-- Reduce one concrete wave at a time instead of normalizing a quantified decision.
private theorem block00 : ∀ w : Fin 4, observed 272 272 0 0 w = some (expected 272 272 0 0 w) := by
  apply waves; all_goals decide +kernel
private theorem block01 : ∀ w : Fin 4, observed 272 272 0 1 w = some (expected 272 272 0 1 w) := by
  apply waves; all_goals decide +kernel
private theorem block10 : ∀ w : Fin 4, observed 272 272 1 0 w = some (expected 272 272 1 0 w) := by
  apply waves; all_goals decide +kernel
private theorem block11 : ∀ w : Fin 4, observed 272 272 1 1 w = some (expected 272 272 1 1 w) := by
  apply waves; all_goals decide +kernel

theorem edgeTile (x y : Fin 2) (w : Fin 4) : observed 272 272 x y w = some (expected 272 272 x y w) := by
  rcases x with ⟨x,hx⟩; rcases y with ⟨y,hy⟩
  have xx : x=0 ∨ x=1 := by omega
  have yy : y=0 ∨ y=1 := by omega
  rcases xx with rfl|rfl <;> rcases yy with rfl|rfl
  · exact block00 w
  · exact block01 w
  · exact block10 w
  · exact block11 w

theorem lane_address (m n bx by_ w acc : Nat) (l : Fin 64) (a : Plane)
    (h : target m n bx by_ w acc = some a) :
    a.atLane l = 2*((256*bx+(GemmMatrix.output w l acc).1)*n+256*by_+(GemmMatrix.output w l acc).2) := by
  rcases Decidable.em (256*bx+(GemmMatrix.output w 0 acc).1<m ∧ 256*by_+(GemmMatrix.output w 0 acc).2<n) with ok|ok
  · rw [target,if_pos ok] at h; cases h
    simp [Plane.atLane,GemmMatrix.output,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    have := Nat.mul_comm n (l.val/16); omega
  · rw [target,if_neg ok] at h; cases h

-- For these ABI shapes, edge predicates never split a single 16x16
-- microtile. Checking the origin therefore bounds *every* active lane.
theorem lane_bounds (m n bx by_ w acc : Nat) (hm : m%16=0) (hn : n%16=0) (l : Fin 64)
    (h : (target m n bx by_ w acc).isSome) :
    256*bx+(GemmMatrix.output w l acc).1 < m ∧ 256*by_+(GemmMatrix.output w l acc).2 < n := by
  rcases Decidable.em (256*bx+(GemmMatrix.output w 0 acc).1<m ∧ 256*by_+(GemmMatrix.output w 0 acc).2<n) with ok|ok
  · clear h
    obtain ⟨x,y⟩ := ok
    simp [GemmMatrix.output] at x y ⊢
    have := l.isLt
    constructor <;> omega
  · rw [target,if_neg ok] at h; cases h

theorem member_iff (m n bx by_ w i : Nat) (p : Plane) :
    (i,p) ∈ expected m n bx by_ w ↔ i<256 ∧ target m n bx by_ w i = some p := by
  simp [expected,List.mem_filterMap,Option.map_eq_some_iff]

open RocmLeanVerify GemmMatrix in
theorem stored_dot (m n bx by_ K : Nat) (hk : K≤1024) (w : Fin 4) (l : Fin 64) (i : Fin 64) (z : Fin 4)
    (p : Plane) (present : (4*i.val+z.val,p) ∈ expected m n bx by_ w)
    (A B : Nat → Nat → BitVec 8) (ha : ∀ r k, (GridDot.eighth (A r k)).isSome)
    (hb : ∀ c k, (GridDot.eighth (B c k)).isSome) :
    let pos := output w l (4*i.val+z.val)
    let a := fun r k => coeff (A (256*bx+r) k); let b := fun c k => coeff (B (256*by_+c) k)
    let fp := GridDot.accum 143 ((List.range K).map (term (operation i) a b w l z))
    p.atLane l = 2*((256*bx+pos.1)*n+256*by_+pos.2) ∧
    fp = ((List.range K).map fun k => a pos.1 k*b pos.2 k).sum*(2^143:Nat) ∧
    ∃ half, Rounding.halfMagnitude (Rounding.pack (if fp<0 then 1 else 0) fp.natAbs) = some half ∧
      2*fp.natAbs ≤ 2*half+2^(Rounding.shift fp.natAbs) ∧ 2*half ≤ 2*fp.natAbs+2^(Rounding.shift fp.natAbs) := by
  exact ⟨lane_address _ _ _ _ _ _ l _ ((member_iff ..).mp present).2,
    fp8_dot (fun r => A (256*bx+r)) (fun c => B (256*by_+c)) (fun r => ha _) (fun c => hb _) K hk w l z i⟩

end GemmOutput
