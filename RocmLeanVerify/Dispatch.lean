import Std

/-! An active lane of a straight-line dispatch prelude. Pointer halves keep
allocation identity, not guessed process addresses. Scalar loads are unavailable
until the zero wait; unsupported operand/address forms fail closed. -/
namespace RocmLeanVerify.Dispatch

inductive Word where
  | bits (n : Nat) | lo (base off : Nat) | hi (base off : Nat) | predicate (bit : Bool)
  deriving DecidableEq, Repr
abbrev Regs := Nat → Option Word
abbrev Mem := Nat → Nat → Option Word  -- immutable (allocation, byte offset)
private def set (r : Regs) (d : Nat) (v : Option Word) : Regs := fun i => if i==d then v else r i
private def val (r : Regs) (i : Nat) := if 128 ≤ i && i ≤ 192 then some (.bits (i-128)) else r i
private def num (r : Regs) (i : Nat) : Option Nat := do
  let .bits x ← val r i | none
  return x

def wide (r : Regs) (i : Nat) : Option Word := do
  guard ((i < 101 && i%2==0) || (256 ≤ i && i < 511))
  match ← r i, ← r (i+1) with
  | .bits x,.bits y => return .bits (x+2^32*y)
  | .lo b a,.hi c z => guard (b==c && a==z); return .lo b a
  | _,_ => none

private def pair (r : Regs) (i : Nat) (x : Nat) :=
  set (set r i (some (.bits (x%2^32)))) (i+1) (some (.bits (x/2^32%2^32)))

-- For adjacent ADD/ADDC the pair sum includes low-word carry even when the
-- allocation's low address is unknown. The ABI assumes no address wrap.
private def prelude (mem : Mem) (r pending : Regs) (scc : Option Nat) : List Nat → Option Regs
  | [] => some r
  | w :: ws => do
    let sd := w/65536%128; let sv := w%256; let sy := w/256%256; let vd := 256+w/2^17%256
    let next := fun d x => prelude mem (set r d (some x)) pending scc ws
    if w == 0xbf8cc07f then return ← prelude mem (fun i => (pending i).orElse fun _ => r i) (fun _ => none) scc ws
    if [0x10c,0x120,0x11d,0x100,0x104,0x103].contains (w/2^23) then
      guard (sd < 102 && (pending sd).isNone)
    if w/2^23 == 0x10c && sy == 255 then
      let k :: tail := ws | none
      return ← prelude mem (set r sd (some (.bits ((← num r sv) &&& k)))) pending none tail
    if w/2^23 == 0x120 && sy == 159 then
      return ← prelude mem (set r sd (some (.bits (if (← num r sv) < 2^31 then 0 else 2^32-1)))) pending none ws
    if w/2^23 == 0x11d && 128 ≤ sy && sy < 192 then
      let .bits x ← wide r sv | none
      guard (sd%2==0 && (pending (sd+1)).isNone)
      return ← prelude mem (pair r sd (x <<< (sy-128))) pending none ws
    if w/2^23 == 0x100 then
      if sy == 255 then
        let k :: tail := ws | none
        let z := (← num r sv)+k
        return ← prelude mem (set r sd (some (.bits (z%2^32)))) pending (some (z/2^32)) tail
      let c :: tail := ws | none
      guard (sv%2==0 && sy%2==0 && sd%2==0 && sd < 101 && c == 0x82000000+(sd+1)*65536+(sy+1)*256+sv+1)
      let .lo base off ← wide r sv | none
      let .bits delta ← wide r sy | none
      guard (off+delta < 2^64 && (pending (sd+1)).isNone)
      let r' := set (set r sd (some (.lo base (off+delta)))) (sd+1) (some (.hi base (off+delta)))
      return ← prelude mem r' pending none tail
    if w/2^23 == 0x104 && sy == 128 then
      let z := (← num r sv)+(← scc)
      return ← prelude mem (set r sd (some (.bits (z%2^32)))) pending (some (z/2^32)) ws
    if w/2^23 == 0x103 then return ← prelude mem (set r sd (some (.bits (((← num r sv)+2^32-(← num r sy))%2^32)))) pending none ws
    if w/0x40000 == 0x3000 || w/0x40000 == 0x3001 then
      let off :: tail := ws | none
      let d := w/64%128; let width := if w/0x40000 == 0x3000 then 1 else 2
      guard (d+width ≤ 102 && w == (if width==1 then 0xc0020000 else 0xc0060000)+64*d+w%64)
      let .lo b a ← wide r (2*(w%64)) | none
      guard ((pending d).isNone && (width==1 || (pending (d+1)).isNone) && (a+off)%4==0 && a+off+4*width ≤ 2^64)
      let x ← mem b (a+off)
      let p := set pending d (some x); let r' := set r d none
      if width==1 then return ← prelude mem r' p scc tail
      let y ← mem b (a+off+4)
      return ← prelude mem (set r' (d+1) none) (set p (d+1) (some y)) scc tail
    if w/2^25 == 18 || w/2^25 == 20 then
      let x ← num r (w%512); let y ← num r (256+w/512%256)
      return ← next vd (.bits (if w/2^25==18 then (y <<< (x%32))%2^32 else x ||| y))
    if w &&& 0xfe01fe00 == 0x7e000200 then return ← next vd (← val r (w%512))
    if w &&& 0xfe01fe00 == 0x7e007000 then
      let .bits x ← wide r (w%512) | none
      return ← prelude mem (pair r vd x) pending scc ws
    if w/2^17 == 0x3ee4 then
      let .bits x ← wide r (w%512) | none
      let .bits y ← wide r (256+w/512%256) | none
      guard (x < 2^63 && y < 2^63)
      return ← next 106 (.predicate (x>y))
    let lo :: tail := ws | none
    let a := lo%512; let b := lo/512%512; let c := lo/2^18%512; let d := w%256
    guard (lo < 2^27 && w/256%256 == 0)
    if w/65536 == 0xd201 then
      return ← prelude mem (set r (256+d) (some (.bits (((← num r a) &&& (← num r b)) ||| (← num r c))))) pending scc tail
    if w/65536 == 0xd28f && c == 0 then
      let .bits y ← wide r b | none
      return ← prelude mem (pair r (256+d) (y <<< ((← num r a)%64))) pending scc tail
    guard ([0xd0e3,0xd0e4,0xd0e6].contains (w/65536) && d%2==0 && d<101 && c==0)
    let .bits x ← wide r a | none
    let .bits y ← wide r b | none
    guard (x < 2^63 && y < 2^63)
    let bit := some (Word.predicate (if w/65536==0xd0e3 then x ≤ y else if w/65536==0xd0e4 then x > y else x ≥ y))
    guard ((pending d).isNone && (pending (d+1)).isNone)
    prelude mem (set (set r d bit) (d+1) bit) pending scc tail

def launch (firstX : Nat) (mem : Mem) (r : Regs) : List Nat → Option Regs
  | w :: rest => do
    guard (w &&& 0xfe01ffff == 0x7e000500 && w/2^17%256 < 102)
    prelude mem (set r (w/2^17%256) (some (.bits firstX))) (fun _ => none) none rest
  | [] => none

end RocmLeanVerify.Dispatch
