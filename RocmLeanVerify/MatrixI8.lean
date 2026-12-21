import Std

/-! Dense, unmodified 16×16 signed-i8 MFMA on a full wave. A/B come from
VGPRs; C/D are four AGPRs. Semantics of the *retired* result only. -/
namespace RocmLeanVerify.MatrixI8

structure Op where
  depth : Nat
  dst : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def decode : List Nat → Option Op
  | [w,src] => do
    let depth ← match w/256 with | 0xd3d780 => some 32 | 0xd3b680 => some 64 | _ => none
    guard (src<2^27) -- no input-bank overrides or broadcast permutation
    let reg := fun n width => 256≤n && n+width≤512 && n%width==0
    let a := src%512; let b := src/512%512; let c := src/2^18
    guard (w%4==0 && reg a (depth/16) && reg b (depth/16) && reg c 4)
    return ⟨depth,w%256,a-256,b-256,c-256⟩
  | _ => none

abbrev Bank := Nat → Nat → Option Nat

/-- One signed fragment byte from one of four 16-lane rows, little endian. -/
def element (v : Bank) (base depth axis k : Nat) : Option Int := do
  let per := depth/4
  let word ← v (base+(k%per)/4) (axis+16*(k/per))
  guard (word<2^32)
  return (BitVec.ofNat 8 (word >>> (8*(k%4)))).toInt

/-- Reserve headroom for the absolute sum: every intermediate signed sum fits
regardless of reduction order. Outside this conservative domain lose the
result; never reuse the previous destination or assume wrap vs saturation. -/
def component (op : Op) (v acc : Bank) (lane z : Nat) : Option Nat := do
  guard (lane<64 && z<4)
  let data ← acc (op.c+z) lane; guard (data<2^32)
  let c := (BitVec.ofNat 32 data).toInt
  guard (c.natAbs + op.depth*16384 < 2^31)
  let row := 4*(lane/16)+z; let col := lane%16
  let products ← (List.range op.depth).mapM fun k => do
    return (← element v op.a op.depth row k) * (← element v op.b op.depth col k)
  return (BitVec.ofInt 32 (c+products.sum)).toNat

def writeback (op : Op) (v acc : Bank) : Bank := fun reg lane =>
  if op.dst≤reg && reg<op.dst+4 then component op v acc lane (reg-op.dst) else acc reg lane

/-- No ordering of up to `depth` signed-byte products can overflow an
intermediate accumulation in the checked domain, even with cancellation. -/
theorem partial_fits (xs : List (BitVec 8 × BitVec 8)) (c : Int) (size : xs.length≤depth)
    (headroom : c.natAbs+depth*16384<2^31) :
    (c+(xs.map (fun (a,b) => a.toInt*b.toInt)).sum).natAbs < 2^31 := by
  have small (v : BitVec 8) : v.toInt.natAbs≤128 := by
    have hi := v.toInt_le; have lo := v.le_toInt; omega
  have bound (ys : List (BitVec 8 × BitVec 8)) : ((ys.map (fun (a,b) => a.toInt*b.toInt)).sum : Int).natAbs ≤ ys.length*16384 := by
    induction ys with
    | nil => decide
    | cons p rest ih =>
      have prod := Nat.mul_le_mul (small p.1) (small p.2)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      apply Nat.le_trans (Int.natAbs_add_le ..); rw [Int.natAbs_mul,Nat.add_comm (rest.length*16384)]
      exact Nat.add_le_add prod ih
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Int.natAbs_add_le ..)
    (Nat.add_le_add_left (Nat.le_trans (bound xs) (Nat.mul_le_mul_right 16384 size)) _)) headroom

/-- Layout/refinement independent of a particular test matrix: projecting
physical fragments that denote A and B yields their dot plus this C. -/
theorem dot (op : Op) (v acc : Bank) (l : Fin 64) (z : Fin 4) (c : UInt32)
    (A B : Nat → Int) (lhs : ∀ k<op.depth, element v op.a op.depth (4*(l.val/16)+z.val) k=some (A k))
    (rhs : ∀ k<op.depth, element v op.b op.depth (l.val%16) k=some (B k))
    (initial : acc (op.c+z.val) l.val=some c.toNat)
    (small : c.toBitVec.toInt.natAbs+op.depth*16384<2^31) :
    writeback op v acc (op.dst+z.val) l.val =
      some (BitVec.ofInt 32 (c.toBitVec.toInt+((List.range op.depth).map fun k => A k*B k).sum)).toNat := by
  have products (ks : List Nat) (bound : ∀ k ∈ ks, k<op.depth) :
      ks.mapM (fun k => do return (← element v op.a op.depth (4*(l.val/16)+z.val) k) *
        (← element v op.b op.depth (l.val%16) k)) = some (ks.map fun k => A k*B k) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have hk := bound k (by simp)
      simp [List.mapM_cons,lhs k hk,rhs k hk]
      have tail := ih (fun i hi => bound i (by simp [hi])); simp at tail; rw [tail]; rfl
  have dest : op.dst+z.val<op.dst+4 := by omega
  simp [writeback,dest,component,l.isLt,z.isLt,initial,c.toNat_lt,small,guard]
  have all := products _ (fun _ => List.mem_range.mp); simp at all; rw [all]; rfl

end RocmLeanVerify.MatrixI8
