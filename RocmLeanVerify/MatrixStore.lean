import Std

/-! Full/empty-EXEC output CFG. Integer lane values are affine in the CDNA
16-column fragment coordinates; a non-affine bit operation must pass an exact
64-lane fit. A global address has one symbolic, nonwrapping output base. -/
namespace RocmLeanVerify.MatrixStore

structure Plane where
  base : Nat
  row : Nat := 0
  col : Nat := 0
  quarter : Nat := 0
  deriving DecidableEq, Repr

def Plane.atLane (a : Plane) (l : Nat) := a.base+a.row*(l/16)+a.col*(l%16)+a.quarter*(l%16/4)
private def lit (x : Nat) : Plane := ⟨x,0,0,0⟩
private def plus (a b : Plane) : Plane := ⟨a.base+b.base,a.row+b.row,a.col+b.col,a.quarter+b.quarter⟩
private def times (a : Plane) (k : Nat) : Plane := ⟨a.base*k,a.row*k,a.col*k,a.quarter*k⟩
private def fit (f : Nat → Nat) : Option Plane := do
  let b := f 0; let c := f 1-b
  let a : Plane := ⟨b,f 16-b,c,f 4-b-4*c⟩
  guard ((List.range 64).all fun l => a.atLane l == f l); return a
private def low32 (a : Plane) : Option Plane := do
  guard (a.base/2^32 == a.atLane 63/2^32)
  return { a with base := a.base%2^32 }
private def constant (a : Plane) : Option Nat := do
  guard (a.row+a.col+a.quarter==0); return a.base
private def mul (a b : Plane) : Option Plane := (constant a).map (times b) <|> (constant b).map (times a)

inductive Word where
  | num (a : Plane) | ptr (off : Plane) | high (off : Plane) | acc (reg : Nat) | half (reg : Nat) | unknown
  deriving DecidableEq, Repr
abbrev Regs := Array (Array Word)
def empty : Regs := Array.replicate 16 (Array.replicate 32 .unknown)
def put (r : Regs) (i : Nat) (v : Word) := r.modify (i/32) fun bank => bank.setIfInBounds (i%32) v
private def reg (r : Regs) (i : Nat) := (r[i/32]?.bind fun b => b[i%32]?).getD .unknown
private def src (r : Regs) (i : Nat) := if 128≤i && i≤192 then Word.num (lit (i-128))
  else if 193≤i && i≤208 then .num (lit (2^32-(i-192))) else reg r i
private def num : Word → Option Plane | .num a => some a | _ => none
private def pair (r : Regs) (i : Nat) : Option Word := do
  guard ((i<101 && i%2==0) || (256≤i && i<511))
  match reg r i, reg r (i+1) with
  | .ptr a,.high b => guard (a==b); return .ptr a
  | .num a,.num b => return .num (plus a (times b (2^32)))
  | _,_ => none
private def pairSet (r : Regs) (d : Nat) : Word → Option Regs
  | .num a => do
    guard (a.atLane 63 < 2^64)
    let raw : Plane := ⟨a.base%2^32,a.row%2^32,a.col%2^32,a.quarter%2^32⟩
    let lo ← low32 raw
    let hi : Plane := ⟨a.base/2^32,a.row/2^32,a.col/2^32,a.quarter/2^32⟩
    return put (put r d (.num lo)) (d+1) (.num hi)
  | .ptr a => do guard (a.atLane 63 < 2^64); return put (put r d (.ptr a)) (d+1) (.high a)
  | _ => none
private def mask (r : Regs) (p : Nat) : Option Bool := do
  let a ← num (reg r p); let x ← constant a
  guard ((x==0 || x==0xffffffff) && reg r (p+1)==.num a); return x != 0
private def maskSet (r : Regs) (d : Nat) (p : Bool) :=
  let b := Word.num (lit (if p then 0xffffffff else 0)); put (put r d b) (d+1) b
private def signed (n : Nat) := (BitVec.ofNat 32 n).toInt

abbrev Store := Nat × Plane -- AGPR index after RN conversion, byte offset from C
structure State where
  r : Regs
  exec : Bool := true
  scc : Option Bool := none
  carry : Option (Plane × Plane) := none -- old and new symbolic low pointer
  skip : Nat := 0 -- forward branch in dwords
  stores : List Store := []
  ended : Bool := false

def step (s : State) (ins : List Nat) : Option State := do
  guard (!s.ended)
  if s.skip != 0 then guard (ins.length≤s.skip); return {s with skip := s.skip-ins.length}
  let w :: tail := ins | none
  let r := s.r; let x := w%256; let y := w/256%256; let d := w/65536%128; let op := w/2^23
  let ordinary := fun i => i<102 || (128≤i && i≤208) || (256≤i && i<512)
  let operand := fun i => if i==255 then tail.head?.map (fun n => Word.num (lit n)) else some (src r i)
  let scalar := fun i v => {s with r := put r i v, carry := none, scc := none}
  let vec := fun i v => {s with r := put r i v}
  if w==0xbf810000 && tail.isEmpty then return {s with ended:=true}
  if w/65536==0xbf80 && tail.isEmpty then return s
  if [0xbf86,0xbf87,0xbf88].contains (w/65536) && tail.isEmpty then
    guard (w%65536<32768)
    let p ← if w/65536==0xbf88 then some (!s.exec) else (mask r 106).map fun v => if w/65536==0xbf86 then !v else v
    return {s with skip:=if p then w%65536 else 0}
  if w/65536==0xbf02 && tail.isEmpty then
    let a ← num (src r x) >>= constant; let b ← num (src r y) >>= constant
    return {s with scc:=some (signed a > signed b),carry:=none}
  if w &&& 0xff80ff00==0xbe802000 && tail.isEmpty then
    guard (x%2==0 && d%2==0 && d<101 && x<101)
    return {s with exec:=s.exec && (← mask r x),r:=maskSet r d s.exec,scc:=none,carry:=none}
  if w/65536==0x87fe && x==126 && tail.isEmpty then
    return {s with exec:=s.exec || (← mask r y), scc:=none,carry:=none}
  if op==0x113 && d==106 && x==126 && tail.isEmpty then
    return {s with r:=maskSet r 106 (s.exec && !(← mask r y)),scc:=none,carry:=none}
  if (op==0x10d || op==0x10f) && tail.isEmpty then
    let a ← mask r x; let b ← mask r y; guard (d%2==0 && d<101)
    return {s with r:=maskSet r d (if op==0x10d then a && b else a || b),scc:=none,carry:=none}
  if op==0x10b && tail.isEmpty && x==193 && y==128 && d%2==0 && d<101 then
    return {s with r:=maskSet r d (← s.scc)}
  if w &&& 0xff80ff00==0xbe800100 && tail.isEmpty && (x==128 || x==193) && d%2==0 && d<101 then
    return {s with r:=maskSet r d (x==193)}
  if w &&& 0xff80ff00==0xbe800000 then
    guard (d<102 && tail.length==(if x==255 then 1 else 0)); return {s with r:=put r d (← operand x)}
  if op==0x11d && tail.isEmpty && 128≤y && y<192 && d%2==0 && d<101 then
    let a ← pair r x >>= num; return {s with r:= ← pairSet r d (.num (times a (2^(y-128)))),scc:=none,carry:=none}
  if [0x100,0x102,0x104,0x106,0x11c,0x124,0x12c].contains op then
    guard (d<102 && (ordinary x || x==255) && (ordinary y || y==255) && tail.length==(if x==255 || y==255 then 1 else 0))
    let a ← operand x; let b ← operand y >>= num >>= constant
    if op==0x100 then
      let .ptr old := a | none
      let z := plus old (lit b)
      return {s with r:=put r d (.ptr z),carry:=some (old,z),scc:=none}
    if op==0x104 then
      let .high old := a | none
      let (saved,z) ← s.carry; guard (saved==old && b==0)
      return scalar d (.high z)
    let l ← num a >>= constant
    let val := match op with | 0x102 => (l+b)%2^32 | 0x106 => if signed l < signed b then l else b
                             | 0x11c => (l <<< (b%32))%2^32 | 0x124 => l*b%2^32 | _ => l*b/2^32
    return scalar d (.num (lit val))
  guard (w/2^25 < 64 || tail.length==1)
  let vd := 256+w/2^17%256; let vx := w%512; let vy := 256+w/512%256
  if w &&& 0xfe01fe00==0x7e000200 then
    guard (tail.length==(if vx==255 then 1 else 0) && (ordinary vx || vx==255))
    if !s.exec then return s
    return vec vd (← operand vx)
  if w &&& 0xfe01ff00==0x7e001500 && tail.isEmpty then
    if !s.exec then return s
    let .acc a := reg r vx | none
    return vec vd (.half a)
  if [16,18,19,20,52,53].contains (w/2^25) then
    guard (tail.length==(if vx==255 then 1 else 0) && (ordinary vx || vx==255))
    if !s.exec then return s
    let a ← operand vx >>= num; let b ← num (reg r vy)
    let v ← match w/2^25 with
      | 18 => do let k ← constant a; low32 (times b (2^(k%32)))
      | 52 => low32 (plus a b)
      | 16 => do let k ← constant a; fit fun l => b.atLane l >>> (k%32)
      | 19 => fit fun l => a.atLane l &&& b.atLane l
      | 20 => fit fun l => a.atLane l ||| b.atLane l
      | _ => fit fun l => (a.atLane l + 2^32 - b.atLane l)%2^32
    return vec vd (.num v)
  let lo := tail.headD 0; let dst := 256+w%256
  if w/2^17==0x3ec1 || w/256==0xd0c100 then
    let short := w/2^17==0x3ec1
    guard (s.exec && (if short then tail.isEmpty else tail.length==1 && lo<2^18 && w%256<101 && w%2==0))
    let a ← num (src r (if short then vx else lo%512)); let b ← num (src r (if short then vy else lo/512%512))
    let hi := a.atLane 63; let top := b.atLane 63
    guard (hi/2^31==a.base/2^31 && top/2^31==b.base/2^31)
    let all := signed hi < signed b.base
    guard (all || signed top ≤ signed a.base)
    return {s with r:=maskSet r (if short then 106 else w%256) all}
  guard (tail.length==1)
  if w/256==0xd3d840 && lo/256==0x180001 then return if s.exec then vec dst (.acc (lo%256)) else s
  if w/4096==0xdc688 && lo/65536==127 && w%4096<2048 then
    if !s.exec then return s
    let .ptr p ← pair r (256+lo%256) | none
    let .half a := reg r (256+lo/256%256) | none
    let addr := plus p (lit (w%4096)); guard (addr.atLane 63 < 2^64 && addr.base%2==0 && addr.row%2==0 && addr.col%2==0 && addr.quarter%2==0)
    return {s with stores:=(a,addr)::s.stores}
  guard (s.exec && lo<2^27)
  let a := lo%512; let b := lo/512%512; let c := lo/2^18%512
  if w/65536==0xd1e8 then
    let p := w/256%128; guard (w/32768%2==0 && p%2==0 && p<101)
    let x ← num (src r a); let y ← num (src r b); let z ← pair r c >>= num
    let z := plus (← mul x y) z; guard (z.atLane 63 < 2^64)
    return {s with r:= ← pairSet (maskSet r p false) dst (.num z)}
  if w/256==0xd28500 && c==0 then
    return vec dst (.num (← low32 (← mul (← num (src r a)) (← num (src r b)))))
  if w/256==0xd28f00 && c==0 && 128≤a && a<192 then
    return {s with r:= ← pairSet r dst (.num (times (← pair r b >>= num) (2^(a-128))))}
  guard (w/256==0xd20800 && 128≤b && b<192)
  let x ← pair r a; let y ← pair r c; let k := 2^(b-128)
  let value ← match x,y with
    | .num u,.num v => pure (Word.num (plus (times u k) v))
    | .num u,.ptr v => pure (.ptr (plus (times u k) v))
    | .ptr u,.num v => do guard (k==1); pure (.ptr (plus u v))
    | _,_ => none
  return {s with r:= ← pairSet r dst value}

def stores (regs : Regs) (blocks : List (List (List Nat))) : Option (List Store) := do
  let s ← blocks.foldlM (fun s rows => do
    if s.skip != 0 then
      let size := (rows.map List.length).sum
      if size ≤ s.skip then return {s with skip:=s.skip-size}
    rows.foldlM step s) {r:=regs}
  guard (s.ended && s.skip==0); return s.stores.reverse

end RocmLeanVerify.MatrixStore
