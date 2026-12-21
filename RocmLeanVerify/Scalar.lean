import Std

/-! CDNA4 SOP2 integer ALU (ISA §12.1). Return value and outgoing SCC;
unknown incoming SCC is distinct from carry zero. Fork and trap return are
control transfers, not ALU ops. A word here is mathematical bits, not a pointer. -/
namespace RocmLeanVerify.Scalar

def integer (op : Nat) := op ≤ 52 && op != 41 && op != 43
def dst64 (op : Nat) := (11 ≤ op && op ≤ 35 && op%2 == 1) || op==39 || op==40
def src0Pair (op : Nat) := dst64 op && op != 35
def src1Pair (op : Nat) := dst64 op && op ≤ 27

def eval (op a b : Nat) (scc : Option Bool) : Option (Nat × Option Bool) := do
  guard (integer op)
  let n := if dst64 op then 64 else 32
  let m := 2^n; let mask := m-1
  let a := a%m; let b := b%m
  let signed := fun x => (BitVec.ofNat n x).toInt
  let nz := fun x => (x%m,some (x%m != 0))
  if op==10 || op==11 then return (if ← scc then a else b,scc)
  if op≤5 then
    let carry ← if op==4 || op==5 then scc.map Bool.toNat else some 0
    let sub := op%2==1
    let z := (if sub then a+m-(b+carry) else a+b+carry)%m
    let u := if sub then a<b+carry else a+b+carry≥m
    let s := ((a / (m/2) == b / (m/2)) != sub) && a/(m/2) != z/(m/2)
    return (z,some (if op==2 || op==3 then s else u))
  if op≤9 then
    let less := if op%2==0 then signed a < signed b else a<b
    let first := decide less != (op≥8)
    -- Manual §12.1 specifies >= for MAX; gfx950 captures return SCC=0 on ties.
    return (if first then a else b,if op≥8 && a==b then none else some first)
  if op≤27 then
    let z := match (op-12)/2 with
      | 0 => a &&& b | 1 => a ||| b | 2 => a ^^^ b | 3 => a &&& (mask ^^^ b)
      | 4 => a ||| (mask ^^^ b) | 5 => mask ^^^ (a &&& b) | 6 => mask ^^^ (a ||| b) | _ => mask ^^^ (a ^^^ b)
    return nz z
  if op≤33 then
    let k := b%n
    return nz (if op≤29 then a <<< k else if op≤31 then a >>> k else ((BitVec.ofNat n a).sshiftRight k).toNat)
  if op≤35 then return ((((2^(a%n)-1) <<< (b%n))%m),scc)
  if op==36 then return (a*b%m,scc)
  if op≤40 then
    let offset := b%n; let width := (b/65536)%128
    guard (offset+width ≤ n) -- do not infer signed clipping outside the extracted field
    let v := (a >>> offset)%2^width
    if (op==38 || op==40) && width>0 && v.testBit (width-1) then return nz (v+m-2^width)
    return nz v
  if op==42 then return nz ((BitVec.ofNat 32 (a+m-b)).toInt.natAbs)
  if op==44 then return (a*b/m,scc)
  if op==45 then return ((BitVec.ofInt 64 (signed a*signed b)).toNat/m,scc)
  if op≤49 then
    let sum := (a <<< (op-45))+b
    return (sum%m,some (sum≥m))
  return ((if op==52 then a/65536 else a%65536) + 65536*(if op==50 then b%65536 else b/65536),scc)

/-- SOP1 data operations. A bit scan of an empty set returns a 32-bit -1,
including scans of a 64-bit source. Mask operations use four-lane quads. -/
def unaryOp (op : Nat) := op≤27 || op==40 || op==41 || op==48 || op==55
def unaryDstPair (op : Nat) := (op≤9 || (24≤op && op≤27) || op==41 || op==55) && op%2==1
def unarySrcPair (op : Nat) := (op≤21 || op==41) && op%2==1
def unaryFlag (op : Nat) := (4≤op && op≤7) || (10≤op && op≤13) || op==40 || op==41 || op==48

def unary (op a : Nat) (old : Option Nat) (scc : Option Bool) : Option Nat := do
  guard (unaryOp op)
  let n := if unarySrcPair op then 64 else 32
  let x := BitVec.ofNat n a; let mask := 2^n-1
  if op≤1 then return x.toNat
  if op≤3 then return ← if ← scc then some x.toNat else old
  if op≤5 then return (~~~x).toNat
  if op≤7 || op==40 || op==41 then
    let whole := op≤7
    return (List.range (n/4)).foldl (fun out q =>
      if (x.toNat >>> (4*q))%16==0 then out else out ||| ((if whole then 15 else 1) <<< (if whole then 4*q else q))) 0
  if op≤9 then return x.reverse.toNat
  if op≤13 then return ((List.range n).filter fun i => x.getLsbD i == (op≥12)).length
  if op≤21 then
    let bits := if op≤15 || (op≥20 && x.getLsbD (n-1)) then mask ^^^ x.toNat else x.toNat
    return ((List.range n).find? (fun i => bits.testBit (if op<18 then i else n-1-i))).getD 0xffffffff
  if op≤23 then return (BitVec.ofInt 32 (BitVec.ofNat (if op==22 then 8 else 16) a).toInt).toNat
  if op≤27 then
    let size := if unaryDstPair op then 64 else 32; let bit := 1 <<< (a%size)
    let v ← old
    return if op<26 then v &&& ((2^size-1) ^^^ bit) else v ||| bit
  if op==48 then return (BitVec.ofNat 32 a).toInt.natAbs
  return (List.range 32).foldl (fun out i => if x.getLsbD i then out ||| (3 <<< (2*i)) else out) 0

/-- SOPC 0..11 in register form; CMPK 2..13 reuse the same predicate. -/
def compare32 (op a b : Nat) : Option Bool := do
  guard (op<12)
  let a := BitVec.ofNat 32 a; let b := BitVec.ofNat 32 b
  let lt := if op<6 then a.slt b else a.ult b
  let eq := a==b
  return match op%6 with
    | 0 => eq | 1 => !eq | 2 => !(lt || eq) | 3 => !lt | 4 => lt | _ => lt || eq

end RocmLeanVerify.Scalar
