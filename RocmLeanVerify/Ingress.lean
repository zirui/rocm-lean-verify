import RocmLeanVerify.VMWindow
import RocmLeanVerify.Scalar
import RocmLeanVerify.Compare
import RocmLeanVerify.PackedOp
import RocmLeanVerify.MatrixI8
import RocmLeanVerify.Rounding

/-! Integer/address projection from a wave64 dispatch. Unknown global base
pointers poison their arithmetic, not independent LDS offsets. Only kernarg
SMEM accesses are admitted; data is not visible before its LGKM wait. -/
namespace RocmLeanVerify.Ingress
abbrev RF := Nat → Option Nat
private abbrev modulus := 2^32
private def set (r : RF) (d : Nat) (x : Option Nat) : RF := fun i => if i==d then x else r i
private def kill (r : RF) (d n : Nat) : RF := fun i => if d≤i && i<d+n then none else r i
private def src (r : RF) (i : Nat) := if 128≤i && i≤192 then some (i-128)
  else if 193≤i && i≤208 then some (modulus-(i-192)) else r i
private def signed (x : Nat) : Int := (BitVec.ofNat 32 x).toInt

structure Resource where
  base : Nat
  records : Nat
  control : Nat
  deriving DecidableEq, Repr

/-- Raw, non-swizzled aligned dword packets. Partial clamp is unsupported.
`total` includes SOFFSET, `voff` does not. `capacity` is host backing from
this SRD's base, not its NUM_RECORDS field. -/
def Resource.packet (r : Resource) (capacity width voff total : Nat) : Option (Option Nat) := do
  guard ((width==4 || width==16) && r.control==0x20000 && r.base%width==0 &&
    voff%width==0 && total%width==0 && r.base+capacity≤2^48)
  if voff≥r.records then return none
  guard (voff+width≤r.records && total+width≤capacity); return some (r.base+total)

theorem Resource.packet_bounds (r : Resource) (h : r.packet cap width voff total = some (some p)) :
    p = r.base+total ∧ voff+width≤r.records ∧ total+width≤cap := by
  simp [packet,guard] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  all_goals cases h

inductive Act where
  | fill (pc width m0 resource : Nat) (source : Option Nat) (raw : Option (Resource × Nat) := none)
  | read (pc width dst addr : Nat) | zero (acc : Nat)
  | vmRead (pc dest bytes addr : Nat) | vmStore (pc src bytes addr : Nat)
  | dsStore (pc src addr : Nat) | exitDrain
  | vm0 | partialVM (limit : Nat) | lg0 | barrier | matrix (op : VMWindow.MatrixOp) | first (pc : Nat) (value : Option Nat)
  deriving DecidableEq, Repr
/-- A full-wave VM issue. One packet increments the counter once, even for x4. -/
structure PendingLoad where
  dest : Nat
  count : Nat -- dwords per lane
  address : Nat → Option Nat

structure State where
  r : RF -- scalar registers only
  v : Nat → RF -- VGPR → full-wave lane → value
  pending : List (Nat × Option Nat) := []
  scc : Option Bool := none
  kernarg : Bool := true
  vcc : Option Bool := none -- nonzero projection
  exec : BitVec 64 := -1
  -- Ordered VM stream: loads sample immutable backing, stores contribute a
  -- counter ordinal but no returned VGPR. Check disjoint backing at the caller.
  readVM : Option (Nat → Option UInt32) := none
  vmQueue : List PendingLoad := []
  dsQueue : List PendingLoad := [] -- destination hazards only; DS values remain unknown
  halted : Bool := false
  -- MODE[7:0] in a non-trapping dispatch, no FP16 overflow clamp. Exception
  -- status flags are outside this projection; no mode-changing ops admitted.
  fpMode : Option (BitVec 8) := none
  -- Numeric matrix operations require separate, ready accumulator/VGPR banks.
  acc : Option (Nat → RF) := none
  pendingAcc : Option (Nat → RF) := none

/-- Explicit completion of an isolated matrix op. NOPs do not themselves
assert retirement; no other instruction may use stale operands in flight. -/
def retireMatrix (s : State) : Option State := do
  let result ← s.pendingAcc
  return {s with acc:=some result,pendingAcc:=none}

private def wide (r : RF) (i : Nat) : Option Nat := do
  let lo ← r i; let hi ← r (i+1)
  guard (lo < modulus && hi < modulus)
  return lo + modulus*hi

/-- (first destination, number of dwords). No format conversion or clamped read. -/
def loadRegs : List Nat → Option (Nat × Nat)
  | [w,arg] => do
    let global := w==0xdc508000 || w==0xdc5c8000
    guard ((global && arg<modulus && arg/256%65536==0x7f00 && arg%256<255) ||
      ((w/4096==0xe0501 || w/4096==0xe05c1) && arg/2^21==0x400))
    let d := if global then arg/2^24 else arg/256%256
    let n := if w==0xdc5c8000 || w/4096==0xe05c1 then 4 else 1
    guard (d+n≤256); return (d,n)
  | _ => none

def dwordDest (row : List Nat) : Option Nat := do
  let (d,1) ← loadRegs row | none
  return d

/-- Raw, zero-stride, zero-soffset addressing; only a fully OOB access can be
suppressed. Reject malformed SRDs and partially in-bounds packets. -/
private def rawAccess (s : State) (l : Fin 64) (arg disp bytes : Nat) : Option (Option Nat) := do
  let d := 4*(arg/65536%32)
  guard (arg/2^21==0x400 && (← s.r (d+1))<2^16 && (← s.r (d+3))==0x27000)
  let off := (← s.v (arg%256) l.val) + disp; guard (off<2^32)
  let length ← s.r (d+2)
  if off≥length then return none
  let addr := (← wide s.r d)+off
  guard (off+bytes≤length && addr%bytes==0 && addr+bytes≤2^48); return some addr

/-- Issue address, for the active lane. Narrow forms retain their old contracts. -/
def packetAddress (s : State) (lane : Fin 64) : List Nat → Option Nat
  | [w,arg] => do
    let (_,n) ← loadRegs [w,arg]; let bytes := 4*n
    guard (s.exec.getLsbD lane.val)
    let v := fun i => s.v i lane.val
    if w==0xdc508000 || w==0xdc5c8000 then
      let addr ← wide v (arg%256)
      guard (addr%bytes == 0 && addr+bytes≤2^64); return addr
    (rawAccess s lane arg (w%4096) bytes).join
  | _ => none

/-- Only fully out-of-range raw stores are dropped (§9.1.5.1); a partial
last element, bad config, or unknown live-in is not a suppressed store. -/
def storeAccess (s : State) (l : Fin 64) : List Nat → Option (Option Nat)
  | [w,arg] => do
    if [0xe0601,0xe0701,0xe07c1].contains (w/4096) then
      let bytes := if w/4096==0xe0601 then 1 else if w/4096==0xe0701 then 4 else 16
      guard (s.exec.getLsbD l.val && (bytes != 16 || arg/256%256≤252))
      return ← rawAccess s l arg (w%4096) bytes
    guard (w==0xdc708000 && s.exec.getLsbD l.val && arg/2^24==0 && arg/65536%256<101 && arg/65536%2==0)
    let off ← s.v (arg%256) l; guard (off<2^31)
    let p := (← wide s.r (arg/65536%256))+off; guard (p%4==0 && p+4≤2^64); return some p
  | _ => none

def storeAddress (s : State) (l : Fin 64) (row : List Nat) := (storeAccess s l row).join

def dwordAddress (s : State) (lane : Fin 64) (row : List Nat) : Option Nat := do
  let _ ← dwordDest row; packetAddress s lane row

def install (mem : Nat → Option α) (v : Nat → Nat → Option α) (p : PendingLoad) : Nat → Nat → Option α :=
  fun i lane => if p.dest≤i && i<p.dest+p.count then do
    mem ((← p.address lane)+4*(i-p.dest))
  else v i lane

/-- Replay retiring packets once with address tags. Whenever a tag reaches a
VGPR, the same retirement for arbitrary backing yields exactly that word. -/
theorem install_sound (ps : List PendingLoad) (mem : Nat → Option α)
    (tags : Nat → RF) (v : Nat → Nat → Option α)
    (holds : ∀ i lane a, tags i lane = some a → v i lane = mem a) :
    ∀ i lane a, ps.foldl (install some) tags i lane = some a → ps.foldl (install mem) v i lane = mem a := by
  induction ps generalizing tags v with
  | nil => exact holds
  | cons p rest ih =>
    apply ih
    intro i lane a h; unfold install at *; split at h
    · split <;> try contradiction
      cases hp : p.address lane <;> simp_all
    · split <;> simp_all

/-- Ordinary FP ops which affect only their VGPR destination(s) in the frame
projection. Describe actual source ranges so a forgotten value cannot hide an
unready source. No FP exception traps in this profile. -/
private def fpRegs (w : Nat) (ws : List Nat) : Option (Nat × Nat × List (Nat × Nat)) := do
  let dest := w/2^17%256; let b := w/512%256; let a := w%512
  if [1,2,5,10,11,59].contains (w/2^25) && (a<102 || a≥256) && ws.isEmpty then
    let src := (if a≥256 then [(a-256,1)] else []) ++ [(b,1)]
    return (dest,1,if w/2^25==59 then (dest,1)::src else src)
  if w &&& 0xfe01fe00==0x7e000a00 && a<102 && ws.isEmpty then return (dest,1,[]) -- i32->f32, scalar source
  if [0x7e004500,0x7e001100].contains (w &&& 0xfe01ff00) && ws.isEmpty then return (dest,1,[(a-256,1)]) -- rcp or cvt_i32
  if w/2^25==5 && a==255 && ws.length==1 then return (dest,1,[(b,1)])
  if w/2^25==23 && a≥256 && ws.length==1 then return (dest,1,[(a-256,1),(b,1)]) -- fmamk
  if w &&& 0xfe01fe00==0x7e004800 && a≥256 && ws.isEmpty then return (dest,1,[(a-256,1)]) -- rsq
  let [lo] := ws | none
  if a==250 && (w/2^25==1 || w &&& 0xfe01ffff==0x7e0002fa) then
    guard ([0xff0918,0xff0914,0xff0912,0xff0911,0xaf0942,0xff0943,0xff0941,0xff081b,0xff084e,0xff08b1].contains (lo/256))
    return (dest,1,if w/2^25==1 then [(lo%256,1),(b,1)] else [(lo%256,1)])
  let tag := w/256; let src := lo%512; let rhs := lo/512%512; let last := lo/2^18%512; let mods := lo/2^27
  if [0xd10a00,0xd10b00,0xd10a01,0xd10b01].contains tag && lo<2^18 && [src,rhs].all (fun i => i<102 || i≥256) then
    return (w%256,1,([src,rhs].filter (·≥256)).map fun i => (i-256,1))
  if [0xd1cb00,0xd1de00,0xd1e200].contains tag && (mods==0 || (tag==0xd1cb00 && mods==4)) then
    guard ([src,rhs,last].all fun i => i<102 || (128≤i && i≤208) || i==242 || i≥256)
    return (w%256,1,([src,rhs,last].filter (·≥256)).map (fun i => (i-256,1)))
  let pk ← PackedOp.decode w lo
  let srcs := (pk.operands false ++ pk.operands true).map Prod.fst
  return (pk.dst,2,(srcs.filter (·≥256)).map fun i => (i-256,1))

/-- Unmodified integer VOP2 and its VOP3A encoding. Sources are ordinary
registers, inline integers, or one e32 literal. No carry, clamp or SCC effect. -/
structure IntALU where
  op : Nat
  dst : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def IntALU.decode (w : Nat) (ws : List Nat) : Option IntALU := do
  let ext := w/2^24==0xd1
  let op := if ext then w/65536%256 else w/2^25
  guard ((6≤op && op≤9) || (12≤op && op≤21) || (52≤op && op≤54) || op==61)
  let lo := ws.headD 0
  let a := if ext then lo%512 else w%512; let b := if ext then lo/512%512 else 256+w/512%256
  let reg := fun i => i<102 || (128≤i && i≤208) || i≥256
  guard (if ext then w/256%256==0 && ws.length==1 && lo<2^18 && reg a && reg b &&
           (a≥102 || b≥102 || a==b)
         else ws.length==(if a==255 then 1 else 0) && lo<modulus && (reg a || a==255))
  return ⟨op,if ext then w%256 else w/2^17%256,a,b⟩

def IntALU.eval (op a b : Nat) : Option Nat := do
  let a := BitVec.ofNat 32 a; let b := BitVec.ofNat 32 b
  if 6≤op && op≤9 then
    let x := a.truncate 24; let y := b.truncate 24
    let product := if op≤7 then BitVec.ofInt 64 (x.toInt*y.toInt) else BitVec.ofNat 64 (x.toNat*y.toNat)
    return (product.toNat >>> (if op%2==1 then 32 else 0))%modulus
  let k := a.toNat%32
  let v ← match op with
    | 12 => some (if a.slt b then a else b) | 13 => some (if a.slt b then b else a)
    | 14 => some (if a.ult b then a else b) | 15 => some (if a.ult b then b else a)
    | 16 => some (b >>> k) | 17 => some (b.sshiftRight k) | 18 => some (b <<< k)
    | 19 => some (a &&& b) | 20 => some (a ||| b) | 21 => some (a ^^^ b)
    | 52 => some (a+b) | 53 => some (a-b) | 54 => some (b-a) | 61 => some (~~~(a ^^^ b)) | _ => none
  return v.toNat

def IntALU.apply (i : IntALU) (inputs old : Nat → RF) (active : Nat → Bool) (reg lane : Nat) :=
  if reg==i.dst && active lane then do IntALU.eval i.op (← inputs i.a lane) (← inputs i.b lane) else old reg lane

/-- Renaming cannot change the lane result. `src` maps encoded source slots
(including constants); `dst` maps physical VGPRs. The operand environment
must supply the corresponding values, not a freshly assumed ALU result. -/
theorem IntALU.renamed (i : IntALU) (src dst : Nat → Nat) (unique : ∀ a b, dst a=dst b → a=b)
    (reads old reads' old' : Nat → RF) (active : Nat → Bool)
    (inputs : ∀ a, reads' (src a) = reads a) (prior : ∀ d, old' (dst d) = old d) (d lane : Nat) :
    ({i with dst:=dst i.dst,a:=src i.a,b:=src i.b} : IntALU).apply reads' old' active (dst d) lane =
      i.apply reads old active d lane := by
  have eq : dst d=dst i.dst ↔ d=i.dst := ⟨unique d i.dst,congrArg dst⟩
  by_cases same : d=i.dst <;> simp [IntALU.apply,inputs,prior,same,eq]

inductive AccMove where | read (v a : Nat) | write (a src : Nat) | copy (dst src : Nat)

/-- gfx950 unmodified transfers. The same encoded source field selects
*different* banks for read and write. No literal/DPP/SDWA or e64 ACC move. -/
def AccMove.decode (w : Nat) (ws : List Nat) : Option AccMove := do
  if w &&& 0xfe01ff00==0x7e00a500 && ws.isEmpty then return .copy (w/2^17%256) (w%256)
  let [lo] := ws | none
  guard (lo/512==0x18000000/512)
  let a := lo%512
  if w/256==0xd3d840 && a≥256 then return .read (w%256) (a-256)
  guard (w/256==0xd3d940 && (a≥256 || (128≤a && a≤208)))
  return .write (w%256) a

/-- While a packet is outstanding, admit only instructions whose VGPR reads
and writes are disjoint from its destinations. No alias assumption for unknown opcodes. -/
private def independent (queue : List PendingLoad) (w : Nat) (ws : List Nat) := Id.run do
  if queue.all (fun p => p.count==0) then return true -- stores have no pending destination
  let free := fun d n => queue.all fun p => d+n≤p.dest || p.dest+p.count≤d
  let ordinary := fun i => i<256 || free (i-256) 1
  let lo := ws.headD 0
  if let some op := AccMove.decode w ws then
    return match op with | .read d _ => free d 1 | .write _ a => ordinary a | .copy .. => true
  if let some op := Rounding.halfOp (w::ws) then
    return match op with | .widen d a _ => free d 1 && free a 1 | .pack d a b _ => free d 1 && free a 1 && free b 1
  if let some (dest,count,src) := fpRegs w ws then return free dest count && src.all (fun (i,n) => free i n)
  if [0xe0601,0xe0701,0xe07c1].contains (w/4096) then return free (lo%256) 1 && free (lo/256%256) (if w/4096==0xe07c1 then 4 else 1)
  if w==0xdc708000 || w==0xd81a0000 then return free (lo%256) 1 && free (lo/256%256) 1
  if w/65536==0xd86c then return free (lo%256) 1 && free (lo/2^24) 1
  if let some (dst,count) := loadRegs (w::ws) then
    let width := if w==0xdc508000 || w==0xdc5c8000 then 2 else 1
    return free (lo%256) width && free dst count
  if 0x80000000≤w && w<0xc0000000 || [0x3000,0x3001,0x3002,0x3003].contains (w/0x40000) then return true
  if w/256==0xd20800 then
    let clearPair := fun i => i<256 || free (i-256) 2
    return free (w%256) 2 && clearPair (lo%512) && clearPair (lo/2^18%512)
  if w/256==0xd1fe00 || w/256==0xd10000 then return free (w%256) 1 && ordinary (lo%512) && ordinary (lo/512%512)
  if [0x7e000200,0x7e005800].contains (w &&& 0xfe01fe00) then return free (w/2^17%256) 1 && ordinary (w%512)
  if w/256==0xd28900 then return ordinary (lo%512) -- readlane; scalar destination
  if let some f := Compare.decode w ws then
    let pair := Compare.width f.op==64
    return (f.a<256 || free (f.a-256) (if pair then 2 else 1)) &&
      (f.b<256 || free (f.b-256) (if pair && !Compare.isClass f.op then 2 else 1))
  if let some op := IntALU.decode w ws then return ordinary op.a && ordinary op.b && free op.dst 1
  return false

/-- One instruction of the wave address/control projection. Unknown results
are retained as unknown; successful decoding is not full value semantics. -/
def step (args : Nat → Option Nat) (pc : Nat) (s : State) (row : List Nat) :
    Option (Nat × Option (Nat → Option Act) × State) := if s.halted then none else do
    let w :: ws := row | none
    let npc := pc+4*row.length
    if s.pendingAcc.isSome then
      guard (w/16==0xbf80000 && ws.isEmpty); return (npc,none,s)
    if w/65536==0xd3b6 || w/65536==0xd3d7 then
      let op ← MatrixI8.decode row; let bank ← s.acc
      guard (s.exec == -1 && s.vmQueue.isEmpty && s.dsQueue.isEmpty && s.pending.isEmpty)
      return (npc,none,{s with pendingAcc:=some (MatrixI8.writeback op s.v bank)})
    if w/256==0xd3d940 && ws==[0x18000080] && s.acc.isNone then
      guard (s.exec == -1 && s.vmQueue.isEmpty && s.dsQueue.isEmpty)
      return (npc,some (fun _ => some (.zero (w%256))),s)
    guard (independent s.vmQueue w ws && independent s.dsQueue w ws)
    let next := fun (st : State) => some (npc,(none : Option (Nat → Option Act)),st)
    let emitV := fun (a : Nat → Option Act) (st : State) => some (npc,some a,st)
    let emit := fun a => emitV (fun _ => some a)
    let active := fun lane => s.exec == -1 || s.exec.getLsbD lane
    let vec := fun d f => next {s with v := fun i lane => if i==d && active lane then f lane else s.v i lane}
    let r := s.r; let x := w%256; let y := w/256%256; let d := w/65536%128; let op := w/2^23
    let n := src r
    let atL := fun i lane => if i≥256 then s.v (i-256) lane else n i
    let free := fun reg count => s.pending.all fun item => item.1<reg || reg+count≤item.1
    let scalar := fun reg v flag => next {s with r := set r reg v, scc := flag, kernarg := s.kernarg && reg≥2}
    let lo := ws.headD 0
    if let some bank := s.acc then
      if let some op := AccMove.decode w ws then
        let put := fun dst read => next {s with acc:=some (fun i l => if i==dst && active l then read l else bank i l)}
        match op with
        | .read dst a => return ← vec dst (bank a)
        | .write dst src => return ← put dst (atL src)
        | .copy dst src => return ← put dst (bank src)
    if let some op := Rounding.halfOp row then
      let mode ← s.fpMode
      match op with
      | .widen dst a hi => return ← vec dst (fun l => do return ← Rounding.widen ((← s.v a l) >>> (if hi then 16 else 0)) (mode.getLsbD 6))
      | .pack dst a b bf => return ← vec dst (fun l => do
          let cvt := if bf then Rounding.narrowBF else fun x => Rounding.narrow x (mode.getLsbD 7)
          let lo ← cvt (← s.v a l); let hi ← cvt (← s.v b l)
          return lo+65536*hi)
    if s.readVM.isSome then
      if let some (dest,count,_)  := fpRegs w ws then
        return ← next {s with v := fun i l => if active l && dest≤i && i<dest+count then none else s.v i l}
      if [0xe0601,0xe0701,0xe07c1].contains (w/4096) || w==0xdc708000 then
        let [arg] := ws | none
        let bytes := if w/4096==0xe07c1 then 16 else if w/4096==0xe0601 then 1 else 4
        let addr := fun (l : Fin 64) => storeAccess s l row
        guard ((List.finRange 64).all fun l => !active l.val || (addr l).isSome)
        let event := fun l => if active l then (addr ⟨l%64,Nat.mod_lt _ (by decide)⟩).join.map (.vmStore pc (arg/256%256) bytes) else none
        return ← emitV event {s with vmQueue := s.vmQueue++[⟨256,0,fun _ => none⟩]}
      if w==0xd81a0000 then -- ds_write_b32, zero offset, LDS not GDS
        guard (ws.length==1 && lo<65536 && s.exec == -1)
        return ← emitV (fun l => (s.v (lo%256) l).map (.dsStore pc (lo/256))) s
      if w/256==0xd28900 then -- readlane from VGPR, inline lane index
        guard (ws.length==1 && w%256<102 && lo<2^18 && lo%512≥256 && 128≤lo/512 && lo/512<192 && free (w%256) 1)
        return ← scalar (w%256) (s.v (lo%256) (lo/512-128)) s.scc
    if row==[0xbf810000] then return ← emit .exitDrain {s with halted:=true,vmQueue:=[],dsQueue:=[],pending:=[]}
    if w == 0xbf8cc07f && ws.isEmpty then
      return ← emit .lg0 {s with r := fun i => (s.pending.lookup i).getD (r i), pending := [], dsQueue := []}
    if [0x3000,0x3001,0x3002,0x3003].contains (w/0x40000) then
      let count := 2^(w/0x40000-0x3000); let reg := w/64%128
      guard (ws.length==1 && s.kernarg && w==0xc0020000+Nat.log2 count*0x40000+64*reg &&
        reg+count≤102 && free reg count && lo%4==0)
      let loads := (List.range count).map fun j => (reg+j,args (lo+4*j))
      return ← next {s with r := kill r reg count,pending := loads++s.pending,kernarg := s.kernarg && reg≥2}
    if let some (dest,count) := loadRegs row then
      guard (s.readVM.isSome && s.exec == -1)
      let addr := fun lane => packetAddress s ⟨lane%64,Nat.mod_lt _ (by decide)⟩ row
      guard ((List.range 64).all fun l => (addr l).isSome)
      let req := PendingLoad.mk dest count addr
      return ← emitV (fun lane => (addr lane).map (.vmRead pc dest (4*count)))
        {s with vmQueue := s.vmQueue++[req], v := fun i => if dest≤i && i<dest+count then fun _ => none else s.v i}
    if w/16 == 0xbf8c0f7 && ws.isEmpty then
      let k := w%16; let action := if k==0 then Act.vm0 else .partialVM k
      if let some mem := s.readVM then
        let n := s.vmQueue.length-k
        return ← emit action {s with v := (s.vmQueue.take n).foldl (install fun a => (mem a).map UInt32.toNat) s.v, vmQueue := s.vmQueue.drop n}
      return ← emit action s
    if w==0xd3ac0000 then guard (s.acc.isNone && s.exec == -1); return ← emit (.matrix (← VMWindow.matrixOp row)) s
    if w == 0xbf8a0000 && ws.isEmpty then guard (s.exec == -1); return ← emit .barrier s
    if w/16 == 0xbf80000 && ws.isEmpty then return ← next s
    if w &&& 0xff80ff00 == 0xbe802000 then -- s_and_saveexec_b64
      guard (ws.isEmpty && d%2==0 && d<101 && x%2==0 && (x<101 || x==106) && free d 2)
      let mask := s.exec &&& BitVec.ofNat 64 (← wide r x)
      let saved := s.exec.toNat
      return ← next {s with r := set (set r d (some (saved%modulus))) (d+1) (some (saved/modulus)),
                            kernarg := s.kernarg && d≥2, scc := some (mask != 0), exec := mask}
    if w &&& 0xffffff00 == 0xbefe0100 then -- s_mov_b64 exec, s[A:A+1]
      guard (ws.isEmpty && x%2==0 && x<101)
      return ← next {s with exec := .ofNat 64 (← wide r x)}
    if [0xbf82,0xbf84,0xbf85,0xbf86,0xbf87,0xbf88,0xbf89].contains (w/65536) then
      guard ws.isEmpty
      let branch := w/65536
      let take ← match branch with
        | 0xbf82 => some true | 0xbf84 => s.scc.map Bool.not | 0xbf85 => s.scc
        | 0xbf86 => s.vcc.map Bool.not | 0xbf87 => s.vcc | 0xbf88 => some (s.exec==0) | _ => some (s.exec != 0)
      if !take then return (npc,none,s)
      let target := (npc : Int) + 4*(BitVec.ofNat 16 w).toInt
      guard (0≤target && target<2^64); return (target.toNat,none,s)
    if w==0xe0511000 || w==0xe05d1000 then
      guard (s.readVM.isNone && s.exec == -1 && ws.length==1 && lo/256%256==0 && lo/2^21%8==0 && lo/2^24<102)
      let base ← r 124; let width := if w==0xe0511000 then 4 else 16
      guard (base%width==0 && base+64*width ≤ 2^18)
      let off := fun lane => do return (← r (lo/2^24)) + (← s.v (lo%256) lane)
      let d := 4*(lo/65536%32)
      let desc := do
        let low ← r d; let hi ← r (d+1); guard (hi<2^16)
        return Resource.mk (low+modulus*hi) (← r (d+2)) (← r (d+3))
      return ← emitV (fun lane => some (.fill pc width base d (off lane) (do return (← desc,← s.v (lo%256) lane)))) s
    if w/65536==0xd9fe || w/65536==0xd86c then
      let width := if w/65536==0xd9fe then 16 else 4; let dest := lo/2^24
      guard (s.exec == -1 && ws.length==1 && lo/256%65536==0 && dest+width/4≤256)
      let read := fun lane => do return Act.read pc width dest ((← s.v (lo%256) lane)+w%65536)
      return ← emitV read {s with dsQueue := if s.readVM.isSome then s.dsQueue++[⟨dest,width/4,fun _ => none⟩] else s.dsQueue, v := fun i => if dest≤i && i<dest+width/4 then fun _ => none else s.v i}
    if w/65536 ≥ 0xbf00 && w/65536 ≤ 0xbf13 then
      let k := w/65536-0xbf00
      guard (k != 16 && k != 17 && ws.length==(if x==255 || y==255 then 1 else 0))
      let operand := fun i paired => Id.run do
        if i==255 then return some lo -- unsigned 64-bit data / bit tests zero extend
        if !paired then return if i==126 then some (s.exec.toNat%modulus) else n i
        if 128≤i && i≤192 then return some (i-128)
        if 193≤i && i≤208 then return some (2^64-(i-192))
        if i==126 then return some s.exec.toNat
        return wide r i
      let pairX := k≥14; let pairY := k≥18
      let legal := fun i paired => (i<102 && (!paired || i%2==0)) || i==106 || i==126 || (128≤i && i≤208) || i==255
      guard (legal x pairX && legal y pairY)
      let a ← operand x pairX; let b ← operand y pairY
      let flag ← if k<12 then Scalar.compare32 k a b else if k≥18 then some ((a==b)==(k==18))
        else some (a.testBit (b%(if pairX then 64 else 32)) == (k%2==1))
      return ← next {s with scc := some flag}
    if op≥0x162 && op≤0x16d then -- s_cmpk: signed immediate for I32, zero-extended for U32
      guard (ws.isEmpty && d<102)
      let imm := if op<0x168 then (BitVec.ofInt 32 (BitVec.ofNat 16 w).toInt).toNat else w%65536
      let flag ← Scalar.compare32 (op-0x162) (← r d) imm
      return ← next {s with scc := some flag}
    if op==0x10f && d==126 && x==126 then
      guard (ws.isEmpty && y<101 && y%2==0)
      let mask := s.exec ||| BitVec.ofNat 64 (← wide r y)
      return ← next {s with exec:=mask,scc:=some (mask != 0)}
    if (op==0x113 || op==0x10d) && d==106 && x==126 then
      guard (ws.isEmpty && y<101 && y%2==0)
      let srcMask := BitVec.ofNat 64 (← wide r y)
      let mask := s.exec &&& (if op==0x113 then ~~~srcMask else srcMask)
      return ← next {s with r := set (set r 106 (some (mask.toNat%modulus))) 107 (some (mask.toNat/modulus)),
                            vcc := some (mask != 0), scc := some (mask != 0)}
    if w/2^23==0x17d && Scalar.unaryOp y then
      let sp := Scalar.unarySrcPair y; let dp := Scalar.unaryDstPair y
      guard ((d<102 || (y==0 && d==124)) && (!dp || d%2==0) && free d (if dp then 2 else 1))
      guard (ws.length==(if x==255 then 1 else 0) && ((x<102 && (!sp || x%2==0)) || x==106 || x==126 ||
        (128≤x && x≤208) || (!sp && (x==124 || x==255))))
      let a := if x==126 then some (if sp then s.exec.toNat else s.exec.toNat%modulus)
        else if x==255 then some lo else if !sp then n x else if x≤106 then wide r x
        else if x≤192 then some (x-128) else some (2^64-(x-192))
      let old := if dp then wide r d else r d
      let v := if (y==2 || y==3) && s.scc==some false then old else a.bind fun val => Scalar.unary y val old s.scc
      let flag := if Scalar.unaryFlag y then v.map (· != 0) else s.scc
      if !dp then return ← scalar d v flag
      return ← next {s with r:=set (set r d (v.map (·%modulus))) (d+1) (v.map (·/modulus)),
                            scc:=flag,kernarg:=s.kernarg && d≥2}
    if [0x160,0x161,0x16e,0x16f].contains op then
      guard (ws.isEmpty && (d<102 || d==124) && free d 1)
      let imm := (BitVec.ofInt 32 (BitVec.ofNat 16 w).toInt).toNat
      if op==0x160 then return ← scalar d (some imm) s.scc
      if op==0x161 then return ← scalar d (s.scc.bind fun on => if on then some imm else r d) s.scc
      let z := do Scalar.eval (if op==0x16e then 2 else 36) (← r d) imm s.scc
      return ← scalar d (z.map Prod.fst) (if op==0x16f then s.scc else z.bind Prod.snd)
    if op≥0x100 && Scalar.integer (op-0x100) then
      let k := op-0x100; let pair := Scalar.dst64 k
      guard ((if pair then d%2==0 && d<101 else d<102 || (d==124 && k==2)) &&
        free d (if pair then 2 else 1) && ws.length==(if x==255 || y==255 then 1 else 0))
      let operand := fun i paired => Id.run do
        if !paired then return if i==255 then some lo else n i
        if (i<101 && i%2==0) || i==106 then return wide r i
        if 128≤i && i≤192 then return some (i-128)
        if 193≤i && i≤208 then return some (2^64-(i-192))
        return none
      let legal := fun i paired => (i<102 && (!paired || i%2==0)) || (paired && i==106) || (128≤i && i≤208) || (!paired && (i==124 || i==255))
      guard (legal x (Scalar.src0Pair k) && legal y (Scalar.src1Pair k))
      let a := operand x (Scalar.src0Pair k); let b := operand y (Scalar.src1Pair k)
      let z := do Scalar.eval k (← a) (← b) s.scc
      let v := z.map Prod.fst
      if pair then return ← next {s with r := set (set r d (v.map (·%modulus))) (d+1) (v.map (·/modulus)),
                                         scc := z.bind Prod.snd, kernarg := s.kernarg && d≥2}
      return ← scalar d v (z.bind Prod.snd)
    let vd := w/2^17%256; let a := w%512
    if w &&& 0xfe01ff00==0x7e000500 && ws.isEmpty then
      guard (vd<102 && free vd 1)
      let lane ← (List.range 64).find? active
      let v := atL a lane
      return ← emit (.first pc v) {s with r := set r vd v,kernarg := s.kernarg && vd≥2}
    let vecPair := fun dst (f : Nat → Option Nat) =>
      let update := fun i lane => if !active lane then s.v i lane else if i==dst then (f lane).map (·%modulus)
        else if i==dst+1 then (f lane).map (fun z => z/modulus%modulus) else s.v i lane
      next {s with v := update}
    if w &&& 0xfe01fe00 == 0x7e007000 then -- v_mov_b64, VGPR pair
      guard (ws.isEmpty && a≥256 && a<511 && vd<255)
      return ← vecPair vd (fun lane => wide (fun i => s.v i lane) (a-256))
    if w &&& 0xfe01fe00==0x7e000200 then
      guard (ws.length==(if a==255 then 1 else 0)); return ← vec vd (if a==255 then fun _ => some lo else atL a)
    if let some f := Compare.decode w ws then
      guard (free f.dst 2)
      let mode ← if Compare.isFP f.op then s.fpMode.map (·.getLsbD (if Compare.width f.op==32 then 4 else 6)) else some true
      guard (!Compare.isClass f.op || mode) -- only classify raw denorms in preserve mode
      let pair := Compare.width f.op==64
      let operand := fun i isPair lane => Id.run do
        if i==255 then
          return some (if !isPair then lo else if Compare.isFP f.op then lo*modulus
            else if f.op.testBit 3 then lo else (BitVec.ofInt 64 (signed lo)).toNat)
        if !isPair then return atL i lane
        if 128≤i && i≤192 then return some (i-128)
        if 193≤i && i≤208 then return some (2^64-(i-192))
        return wide (fun j => atL j lane) i
      let bits := (List.range 64).foldlM (fun bits lane => do
        if !active lane then return bits
        let a := Compare.select (← operand f.a pair lane) f.selA
        let rhs := Compare.select (← operand f.b (pair && !Compare.isClass f.op) lane) f.selB
        let b ← Compare.eval f.op a rhs mode
        return if b then bits+2^lane else bits) 0
      let some mask := bits | do
        guard (!Compare.writesExec f.op)
        let unknown := if f.dst==106 then none else s.vcc
        return ← next {s with r:=kill r f.dst 2,vcc:=unknown,kernarg:=s.kernarg && f.dst≥2}
      return ← next {s with r := set (set r f.dst (some (mask%modulus))) (f.dst+1) (some (mask/modulus)),
                            exec := if Compare.writesExec f.op then .ofNat 64 mask else s.exec,
                            vcc := if f.dst==106 then some (mask != 0) else s.vcc, kernarg := s.kernarg && f.dst≥2}
    if w/2^25==0 then -- e32 v_cndmask with VCC predicate and no modifiers
      guard (ws.isEmpty && (a<102 || (128≤a && a≤208) || a==242 || a≥256))
      return ← vec vd (fun lane => do
        if (← wide r 106).testBit lane then s.v (w/512%256) lane
        else if a==242 then some 0x3f800000 else atL a lane)
    if w &&& 0xfe01fe00==0x7e005800 then
      guard (ws.isEmpty && (a<102 || (128≤a && a≤208) || a≥256))
      return ← vec vd (fun lane => (atL a lane).map (fun z => (BitVec.ofNat 32 z).reverse.toNat))
    if let some alu := IntALU.decode w ws then
      let reads := fun i l => if i==255 then some lo else atL i l
      return ← next {s with v:=alu.apply reads s.v active}
    guard (ws.length==1)
    let a := lo%512; let b := lo/512%512; let c := lo/2^18%512; let tag := w/256
    if tag == 0xd20800 then -- v_lshl_add_u64, ordinary pairs and inline shift
      let pair := fun i => (i<101 && i%2==0) || (256≤i && i<511)
      guard (lo<2^27 && pair a && pair c && (a≥256 || c≥256 || a==c) && 128≤b && b≤132 && w%256<255)
      return ← vecPair (w%256) (fun lane => do return ((← wide (fun i => atL i lane) a) <<< (b-128)) + (← wide (fun i => atL i lane) c))
    if w/65536==0xd1e0 && s.readVM.isSome then -- div_scale writes the VGPR *and* a predicate pair
      let sd := w/256%256
      guard (lo<2^27 && sd%2==0 && (sd<101 || sd==106) && free sd 2 &&
        [a,b,c].all (fun i => i<102 || (128≤i && i≤208) || i==242 || i≥256))
      return ← next {s with r:=kill r sd 2, kernarg:=s.kernarg && sd≥2, vcc:=if sd==106 then none else s.vcc,
                            v:=fun i lane => if i==w%256 && active lane then none else s.v i lane}
    if tag==0xd10000 then -- unmodified v_cndmask_b32_e64
      guard (lo<2^27 && c%2==0 && (c<101 || c==106) && [a,b].all (fun i => i<102 || (128≤i && i≤208) || i≥256))
      return ← vec (w%256) (fun lane => do atL (if (← wide r c).testBit lane then b else a) lane)
    if tag == 0xd1fe00 then -- v_add_lshl_u32, no modifiers
      guard (lo < 2^27 && [a,b].all (fun i => i<102 || (128≤i && i≤208) || i≥256) && 128 ≤ c && c < 160)
      return ← vec (w%256) (fun lane => do return (((← atL a lane) + (← atL b lane)) <<< (c-128)) % modulus)
    guard ([0xd28500,0xd1c800,0xd1f300,0xd1ff00,0xd20000,0xd20100,0xd20200].contains tag && lo<2^27 ||
      (tag==0xd23406 && lo/2^27==24) || (tag==0xd23405 && lo/2^27==17))
    guard ([a,b,c].all (fun i => i<102 || (128≤i && i≤208) || i≥256) && (tag != 0xd28500 || c==0))
    let v := fun lane => do
      let x ← atL a lane; let y ← atL b lane
      if tag==0xd28500 then return x*y%modulus
      let z ← atL c lane
      match tag with
      | 0xd1c800 => return (x >>> (y%32)) % 2^(z%32)
      | 0xd1f300 => return ((x ^^^ y)+z)%modulus | 0xd1ff00 => return (x+y+z)%modulus
      | 0xd20000 => return ((x <<< (y%32)) ||| z)%modulus
      | 0xd20100 => return (x &&& y) ||| z | 0xd20200 => return x ||| y ||| z
      | 0xd23406 => return y ^^^ (x ||| z) -- truth table 0x36
      | _ => return (x &&& z) ^^^ y -- truth table 0x6c
    vec (w%256) v

/-- Replay a bounded window using `step`. Forward branches skip complete rows;
the original loop-window interface admits a backward latch only at the end. -/
def runRows (fullOnly : Bool) (args : Nat → Option Nat) (pc skip : Nat) (s : State) :
    List (List Nat) → Option (Nat × List (Nat → Option Act) × State)
  | [] => some (pc+skip,[],s)
  | row :: rows => do
    let w :: _ := row | none
    let size := 4*row.length; let npc := pc+size
    if skip != 0 then
      guard (size ≤ skip); return ← runRows fullOnly args npc (skip-size) s rows
    guard (rows.isEmpty || (w != 0xbf810000 && !(w/65536 == 0xbf84 && w%65536≥32768)))
    let (target,evt,out) ← step args pc s row
    guard (!fullOnly || (s.exec == -1 && out.exec == -1))
    if target < npc then guard rows.isEmpty; return (target,evt.toList,out)
    let (finish,es,final) ← runRows fullOnly args npc (target-npc) out rows
    return (finish,evt.elim es (· :: es),final)

abbrev run := runRows true

/-- Byte-relative instruction starts from a bound entry; a trailing word of a
multiword instruction has no fetchable row of its own. -/
def image (rows : List (List Nat)) : Array (List Nat) :=
  (rows.flatMap fun r => r :: List.replicate (r.length-1) []).toArray

inductive Outcome where
  | halted (pc : Nat) (s : State) (events : List (Nat → Option Act))
  | unsupported (pc : Nat) | badPC (pc : Nat) | fuel (pc : Nat)

/-- General branches fetch from the new PC. Running out of fuel is not a hang proof. -/
def execute (args : RF) (text : Array (List Nat)) (base : Nat) : Nat → Nat → State → Outcome
  | fuel,pc,s => Id.run do
    if s.halted then return .halted pc s []
    let k+1 := fuel | return .fuel pc
    if pc<base || (pc-base)%4 != 0 then return .badPC pc
    let some row := text[(pc-base)/4]? | return .badPC pc
    if row.isEmpty then return .badPC pc
    let some (target,event,out) := step args pc s row | return .unsupported pc
    match execute args text base k target out with
    | .halted endPC final tail => return .halted endPC final (event.elim tail (· :: tail))
    | failure => return failure
termination_by structural fuel => fuel

end RocmLeanVerify.Ingress
