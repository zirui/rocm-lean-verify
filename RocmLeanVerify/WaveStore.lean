import Std

/-! Full and prefix-masked vector memory CFGs. Branches test a whole-wave
predicate; inactive lanes keep their VGPRs. Bases name distinct aligned,
nonwrapping allocations. No numeric address can be promoted to a pointer. -/
namespace RocmLeanVerify.WaveStore

/-- Byte/element offset `bias + stride*lane`. Constant operands have stride zero. -/
structure Aff where
  bias : Nat
  stride : Nat := 0
  deriving DecidableEq, Repr
instance : Coe Nat Aff := ⟨fun n => ⟨n,0⟩⟩
instance (n : Nat) : OfNat Aff n := ⟨⟨n,0⟩⟩
def Aff.atLane (x : Aff) (lane : Nat) := x.bias+x.stride*lane
private def plus (x y : Aff) : Aff := ⟨x.bias+y.bias,x.stride+y.stride⟩
private def scale (x : Aff) (k : Nat) : Aff := ⟨x.bias*k,x.stride*k⟩

inductive Cell where
  | number (n : Aff) | pointer (base : Nat) (off : Aff) | upper (lowReg : Nat) | payload (source : Nat)
  | input (base : Nat) (off : Aff) | highPtr (base : Nat) (off : Aff)
  deriving DecidableEq, Repr
abbrev Regs := Nat → Option Cell
abbrev Masks := Nat → Option Nat -- exactly lanes [0,count), keyed by first SGPR
abbrev Write := Nat × Nat × Nat -- allocation, byte offset, VGPR source/destination
abbrev Access := Nat × Aff × Nat
abbrev Memory := Nat → Aff → Option Cell

structure State where
  r : Regs
  m : Masks
  exec : Nat := 64
  vccNZ : Bool := false
  vm : List (Nat × Cell) := []
  lg : List (Nat × Cell) := []

private def available (s : State) (d width : Nat) :=
  (s.vm++s.lg).all fun (i,_) => i < d || i ≥ d+width

private def pairVal (r : Regs) (i : Nat) : Option Cell := do
  guard ((i < 101 && i%2==0) || (256 ≤ i && i < 511))
  let x ← r i
  match x, ← r (i+1) with
  | _, .upper d => guard (d==i); return x
  | .number a,.number b => return .number (plus a (scale b (2^32)))
  | .pointer a off,.highPtr b y => guard (a==b && off==y); return x
  | _,_ => none

private def add (x y : Cell) (k : Nat) : Option Cell := do
  match x,y with
  | .number a,.number b => let z := plus (scale a (2^k)) b; guard (z.atLane 63 < 2^64); return .number z
  | .number a,.pointer b off => let z := plus (scale a (2^k)) off; guard (z.atLane 63 < 2^64); return .pointer b z
  | .pointer b off,.number a => let z := plus a off; guard (k==0 && z.atLane 63 < 2^64); return .pointer b z
  | _,_ => none

/-- Some memory selects a load-only region ending at the next arithmetic PC.
Stores instead require s_endpgm. No unchecked fall-through in either mode. -/
def walk (code : Array Nat) (first last : Fin 64) (mem : Option Memory) (fuel pc : Nat) (s : State) :
    Option (List Access × State) := do
  if mem.isSome && pc == code.size then
    guard (s.vm.isEmpty && s.lg.isEmpty); return ([],s)
  let fuel+1 := fuel | none
  let w ← code[pc]?
  let cont := walk code first last mem fuel
  let go := fun n => cont n s
  guard (first.val ≤ last.val && (last.val < s.exec || s.exec ≤ first.val))
  let active := last.val < s.exec
  if w == 0xbf810000 then guard mem.isNone; return ([],s)
  if w/65536 == 0x89ea && w%256 == 126 then
    return ← cont (pc+1) {s with vccNZ := s.exec > (← s.m (w/256%256))}
  if w == 0xbe800180 then
    return ← cont (pc+1) {s with m := fun i => if i==0 then some 0 else s.m i,
                                 r := fun i => if i<2 then none else s.r i}
  if w &&& 0xff80ff00 == 0xbe802000 then
    let src := w%256; let d := w/65536%128
    guard (src%2==0 && d%2==0 && d<101 && src<101 && available s d 2)
    return ← cont (pc+1) {s with exec := min s.exec (← s.m src),
                                 m := fun i => if i==d then some s.exec else s.m i,
                                 r := fun i => if i==d || i==d+1 then none else s.r i}
  if w/65536 == 0x87fe && w%256 == 126 then
    return ← cont (pc+1) {s with exec := max s.exec (← s.m (w/256%256))}
  if [0xbf82,0xbf87,0xbf88,0xbf89].contains (w/65536) then
    let take := match w/65536 with | 0xbf82 => true | 0xbf87 => s.vccNZ | 0xbf88 => s.exec==0 | _ => s.exec != 0
    let imm := w%65536
    if take && imm ≥ 32768 then guard (pc+1+imm ≥ 65536)
    return ← go (if !take then pc+1 else if imm < 32768 then pc+1+imm else pc+1+imm-65536)
  if w == 0xbf800000 then return ← go (pc+1)
  if [0xbf8cc07f,0xbf8c0070,0xbf8c0f70,0xbf8c0f73].contains w then
    guard (w != 0xbf8c0f73 || s.vm.isEmpty) -- no unsupported partial retirement
    let lg := w==0xbf8cc07f || w==0xbf8c0070; let vm := w==0xbf8c0f70 || w==0xbf8c0070
    let done := (if lg then s.lg else []) ++ (if vm then s.vm else [])
    return ← cont (pc+1) {s with r := fun i => (done.lookup i).orElse fun _ => s.r i,
                                 vm := if vm then [] else s.vm, lg := if lg then [] else s.lg}
  if w &&& 0xfe01ffff == 0x7e000280 then
    let d := 256+w/2^17%256
    guard (!active || available s d 1)
    return ← cont (pc+1) {s with r := fun i => if active && i==d then some (.number 0) else s.r i}
  if w &&& 0xff80ff00 == 0xbe800000 then
    let d := w/65536%128; let a := w%256
    guard (d<102 && available s d 1)
    let x ← if a==255 then code[pc+1]?.map (fun n => Cell.number n) else s.r a
    return ← cont (pc+(if a==255 then 2 else 1)) {s with
      r := fun i => if i==d then some x else s.r i
      m := fun i => if i==d/2*2 then none else s.m i}
  let lo ← code[pc+1]?
  if w/256 == 0xd20800 then
    guard (lo < 2^27 && lo/512%512 ≥ 128 && lo/512%512 ≤ 132 && w%256 < 255)
    if !active then return ← go (pc+2)
    let d := 256+w%256
    guard (available s d 2)
    let z ← add (← pairVal s.r (lo%512)) (← pairVal s.r (lo/2^18%512)) (lo/512%512-128)
    return ← cont (pc+2) {s with r := fun i => if i==d then some z else if i==d+1 then some (.upper d) else s.r i}
  if [0x3000,0x3001,0x3002].contains (w/0x40000) then
    let read ← mem; let width := 2^(w/0x40000-0x3000); let d := w/64%128
    guard (w==0xc0020000+(Nat.log2 width)*0x40000+64*d+w%64 && d+width≤102 && available s d width)
    let .pointer b off ← pairVal s.r (2*(w%64)) | none
    let data ← (List.range width).mapM fun j => do return (d+j, ← read b (plus off (lo+4*j : Nat)))
    return ← cont (pc+2) {s with
      lg := data++s.lg
      r := fun i => if d≤i && i<d+width then none else s.r i
      m := fun i => if i<d+width && d<i+2 then none else s.m i}
  let width ← match w/4096 with | 0xdc508 | 0xdc708 => some 1 | 0xdc5c8 | 0xdc7c8 => some 4 | _ => none
  let load := w/4096 == 0xdc508 || w/4096 == 0xdc5c8
  guard (load == mem.isSome && w%4096 < 2048 && lo/65536%256 == 127 && lo%256 < 255)
  if !active then return ← go (pc+2)
  let .pointer base off ← pairVal s.r (256+lo%256) | none
  let a := plus off (w%4096 : Nat)
  guard (a.atLane last.val+4*width ≤ 2^64 && a.bias%(4*width)==0 && a.stride%(4*width)==0)
  if let some read := mem then
    let d := lo/2^24; guard (lo/256%256==0 && d+width≤256 && available s (256+d) width)
    let data ← (List.range width).mapM fun j => do return (256+d+j, ← read base (plus a (4*j : Nat)))
    let (later,out) ← cont (pc+2) {s with vm := data++s.vm, r := fun i => if 256+d≤i && i<256+d+width then none else s.r i}
    return ((List.range width).map (fun j => (base,plus a (4*j : Nat),d+j)) ++ later,out)
  guard (lo/2^24==0 && lo/256%256+width ≤ 256)
  let stores ← (List.range width).mapM fun j => do
    let .payload src ← s.r (256+lo/256%256+j) | none
    return (base,plus a (4*j : Nat),src)
  let (later,out) ← go (pc+2); return (stores++later,out)
termination_by structural fuel

def run (code : Array Nat) (lane : Fin 64) (fuel pc exec : Nat) (vccNZ : Bool) (m : Masks) (r : Regs) :=
  (walk code lane lane none fuel pc ⟨r,m,exec,vccNZ,[],[]⟩).map fun (xs,_) =>
    xs.map fun x : Access => (x.1,x.2.1.atLane lane.val,x.2.2)

end RocmLeanVerify.WaveStore
