import Std

/-! Straight-line projection for an active lane. A mask operand denotes this
lane's bit, never an integer SGPR value. An unneeded ALU result can be forgotten
only if all its destinations are killed. No branch, memory op or EXEC write. -/
namespace RocmLeanVerify.Lane

abbrev B := BitVec 32
inductive Value where | num (x : B) | bit (x : Bool) | maskHigh deriving DecidableEq
abbrev Regs := Nat → Option Value  -- ordinary SGPR, VCC=106:107, VGPR=256+

def number (r : Regs) (i : Nat) : Option B := do
  if 128 ≤ i && i ≤ 192 then return .ofNat 32 (i-128)
  let .num x ← r i | none
  return x

def bit (r : Regs) (p : Nat) : Option Bool := do
  let .bit x ← r p | none
  guard (r (p+1) == some .maskHigh)
  return x

private def set (r : Regs) (i : Nat) (x : Option Value) : Regs := fun j => if i == j then x else r j
private def pair (r : Regs) (i : Nat) (x y : Option Value) := set (set r i x) (i+1) y
-- The high half validates the pair, not a second copy of the predicate. A
-- clobber of either half still invalidates the read.
private def mask (r : Regs) (i : Nat) (x : Option Bool) := pair r i (x.map .bit) (some .maskHigh)

def wide (r : Regs) (i : Nat) : Option Nat := do
  if i == 128 then return 0
  guard ((i < 101 && i%2 == 0) || (256 ≤ i && i < 511))
  return (← number r i).toNat + 2^32*(← number r (i+1)).toNat

private def regular (i : Nat) := i < 102 || (128 ≤ i && i ≤ 192) || (256 ≤ i && i < 512)
private def scalarPair (i : Nat) := i%2 == 0 && (i < 101 || i == 106)

def eval (r : Regs) : List Nat → Option Regs
  | [] => some r
  | w :: ws => do
    let sd := w/65536%128; let vd := 256 + w%256
    let d := 256 + w/2^17%256; let a := w%512; let b := 256 + w/512%256
    let n := number r
    if w/2^23 == 0x160 && sd < 102 && w%65536 < 32768 then
      return ← eval (set r sd (some (.num (.ofNat 32 (w%65536))))) ws
    if w/2^25 == 19 && a == 255 then -- v_and_b32 literal
      let lit :: rest := ws | none
      return ← eval (set r d ((n b).map fun x => .num (x &&& .ofNat 32 lit))) rest
    if w/2^25 == 20 || w/2^25 == 52 || w/2^25 == 19 then
      let v := do let x ← n a; let y ← n b
                  return Value.num (if w/2^25 == 20 then x ||| y else if w/2^25 == 52 then x+y else x &&& y)
      guard (regular a)
      return ← eval (set r d v) ws
    if w/2^17 == 0x3ec4 then -- v_cmp_gt_i32_e32 vcc
      guard (regular a)
      return ← eval (mask r 106 (do return (← n b).slt (← n a))) ws
    if w/2^23 == 0x10d then -- s_and_b64; paired predicate operands
      let p := w%256; let q := w/256%256
      guard (scalarPair sd && scalarPair p && scalarPair q)
      return ← eval (mask r sd (do return (← bit r p) && (← bit r q))) ws
    -- These operations cannot affect a known result except through their named
    -- destinations. SCC is not in the state; no instruction below reads it.
    if [0x120,0x124,0x12d,0x12c,0x102].contains (w/2^23) && sd < 102 then
      guard (w%256 != 255 && w/256%256 != 255)
      return ← eval (set r sd none) ws
    if (w/2^23 == 0x11d || w &&& 0xff80ff00 == 0xbe800100) && scalarPair sd then
      guard (w%256 != 255 && w/256%256 != 255)
      return ← eval (pair r sd none none) ws
    if w/2^25 == 17 || w &&& 0xfe01fe00 == 0x7e000200 then
      guard (regular a)
      return ← eval (set r d none) ws
    let lo :: rest := ws | none
    let x := lo%512; let y := lo/512%512; let z := lo/2^18%512; let op := w/65536
    guard (lo < 2^27 && x != 255 && y != 255 && z != 255)
    if op == 0xd1e8 && w/32768%2 == 0 && vd < 511 then -- v_mad_u64_u32
      let p := w/256%128
      guard (scalarPair p)
      let sum := do return (← n x).toNat * (← n y).toNat + (← wide r z)
      let r' := mask r p (sum.map (· ≥ 2^64))
      return ← eval (pair r' vd (sum.map fun k => .num (.ofNat 32 k))
        (sum.map fun k => .num (.ofNat 32 (k/2^32)))) rest
    guard (w/256%256 == 0)
    if op == 0xd0c4 || op == 0xd0cc then
      let p := w%256
      guard (scalarPair p && z == 0)
      return ← eval (mask r p (do let l ← n x; let h ← n y
                                  return if op == 0xd0c4 then h.slt l else h.ult l)) rest
    if op == 0xd28f || op == 0xd208 then
      guard (vd < 511)
      return ← eval (pair r vd none none) rest
    if op == 0xd1ff then return ← eval (set r vd none) rest
    let v : Option B := do
      let l ← n x; let h ← n y
      if op == 0xd285 then return l*h
      let k ← n z
      if op == 0xd1fd then return (l <<< (h.toNat%32)) + k
      return (l &&& 0xffffff)*(h &&& 0xffffff) + k
    guard ((op == 0xd285 && z == 0) || op == 0xd1fd || op == 0xd1c3)
    eval (set r vd (v.map .num)) rest

end RocmLeanVerify.Lane
