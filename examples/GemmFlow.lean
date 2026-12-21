import GemmLaunch
import RocmLeanVerify.Retirement

open RocmLeanVerify.Ingress RocmLeanVerify.VMWindow
namespace GemmFlow

-- Distinct, aligned ABI pointers. Low words near a 4GiB carry exercise
-- real 64-bit base construction; the backing contract covers rounded tiles.
def base (arg : Nat) := (arg+1)*2^32-256
def args (m n k off : Nat) : Option Nat :=
  if off<40 && off%4==0 then some (if off%8==0 then base (off/8)%2^32 else base (off/8)/2^32)
  else match off with
  | 40 => some m | 44 => some n | 48 => some k | 56 => some ((m+255)/256) | 60 => some ((n+255)/256) | _ => none

-- Token for the first byte of a pinned operand dword. `origin` is a
-- 16-row fragment origin, not an observed VGPR or LDS address.
def operandWord (ptr origin k epoch l j : Nat) :=
  ptr+(origin+l%16)*k+128*epoch+64*(j/4)+16*(l/16)+4*(j%4)

theorem operand_byte (ptr origin k epoch : Nat) (axis : Fin 16) (depth : Fin 128) :
    let l := axis.val+16*(depth.val/16%4); let j := 4*(depth.val/64)+depth.val%16/4
    operandWord ptr origin k epoch l j + depth.val%4 = ptr+(origin+axis.val)*k+128*epoch+depth.val := by
  have ha := axis.isLt; have hd := depth.isLt
  have row : (axis.val+16*(depth.val/16%4))%16=axis.val := by omega
  simp only [operandWord,row]; omega

abbrev Stream := List (Nat → Option Act)

def entry := safePrologue.set 104 [0xbf871d1c]

def launch (m n k bx by_ w : Nat) (prefixCode := entry) := Id.run do
  let rf := fun i => if i==2 then some bx else if i==3 then some by_ else none
  let v := fun i l => if i==0 then some (64*w+l) else none
  return run (args m n k) 0 0 {r:=rf,v:=v} prefixCode

def wave (m n k bx by_ w : Nat) (prefixCode := entry) (exitCode := GemmMatrix.readyExit) : Option (Stream × State) := do
  let step := run (args m n k)
  guard (safePrologue[104]? == some [0xbf871d12])
  let (head,pre,s) ← launch m n k bx by_ w prefixCode
  let mut pc := head; let mut r := s; let mut stream := pre
  for _ in List.range (k/128-3) do
    guard (pc==0x12f4)
    let (next,es,out) ← step pc 0 r guardedWords
    pc := next; r := out; stream := stream++es
  guard (pc==(if k==384 then 0x1b7c else 0x1b74))
  let (endPC,es,s) ← step pc 0 r (exitCode.drop (if k==384 then 1 else 0))
  guard (endPC==0x2dec)
  return (stream++es,s)

-- Check actual loop-to-output live-ins after the last MFMA, rather than
-- introducing fresh numeric assumptions at the epilogue boundary.
def outputInputs (m n bx by_ w : Nat) (s : State) :=
  s.pending.isEmpty && ([(16,256*by_),(17,0),(18,base 4%2^32),(19,base 4/2^32),(20,n-256*by_),
    (21,m-256*bx),(22,256*bx),(23,0),(48,m),(49,n)] : List (Nat × Nat)).all (fun (r,x) => s.r r == some x) &&
  (List.range 64).all (fun l => s.v 0 l == some (64*w+l) && s.v 1 l == some w && s.v 3 l == some l &&
    s.v 10 l == some (l%16) && s.v 11 l == some (1024*(w%2)))

-- Data/scale buffers have separate, nonaliasing backing. Zero is the raw
-- hardware clamp token; other tokens identify aligned global dwords, not
-- their contents. Each LDS cell records its writer and last DS consumer.
private structure Cell where
  source : Nat := 0
  writer : Nat := 0
  vm : Nat := 0
  ds : Nat := 0
  deriving Inhabited

/-- Interpret one uniform four-wave protocol. The two publication frontiers
are per-wave issue ordinals at the most recent proven rendezvous; we do not
use simulation order to excuse an unpublished write or undrained reader. -/
def route (m n k bx by_ : Nat) (prefixCode := entry) (exitCode := GemmMatrix.readyExit) : Option Nat := do
  let mut waves : Array Stream := #[]
  for w in List.range 4 do
    let (events,s) ← wave m n k bx by_ w prefixCode exitCode; guard (outputInputs m n bx by_ w s)
    waves := waves.push events
  let mut lds : Array Cell := Array.replicate (147456/4) {}
  let mut regs := Array.replicate (256*256) (0,0)
  let mut counts : RocmLeanVerify.Retirement.Count := {}
  let mut matrices := 0; let mut zeros := 0
  for _ in List.range (waves[0]!).length do
    let mut stepKind : Option (Nat × Nat) := none
    for w in List.range 4 do
      let f::rest := waves[w]! | none
      waves := waves.set! w rest
      let act ← f 0
      let kind := match act with
        | .fill .. => (0,0) | .read .. => (1,0) | .matrix op => (2,op.dst)
        | .vm0 => (3,0) | .partialVM lim => (3,lim) | .lg0 => (4,0) | .barrier => (5,0)
        | .first .. => (6,0) | .zero d => (7,d)
        | .vmRead .. | .vmStore .. | .dsStore .. | .exitDrain => (8,0)
      guard (kind.1 < 8 && stepKind.all (·==kind)); stepKind := some kind
      match act with
      | .fill _ width start res _ _ =>
        let arg := match res with | 0 => 0 | 8 => 1 | 4 => 2 | _ => 3
        guard ([0,4,8,12].contains res && width==(if arg<2 then 16 else 4))
        let stride := if arg<2 then k else k/8; let origin := 256*(if arg%2==0 then bx else by_)
        let dim := if arg%2==0 then m else n
        let desc : Resource := ⟨base arg+origin*stride,(dim-origin)*stride,0x20000⟩
        for l in List.range 64 do
          let some (.fill _ _ _ _ (some off) (some (actual,voff))) := f l | none
          guard (actual==desc)
          let source ← actual.packet ((((dim+255)/256)*256-origin)*stride) width voff off
          for j in List.range (width/4) do
            let i := start/4+l*(width/4)+j
            let old ← lds[i]?
            guard (old.ds≤counts.dsPub && (old.writer==w || old.vm≤counts.vmPub))
            lds := lds.set! i ⟨(source.map (·+4*j)).getD 0,w,counts.vm+1,old.ds⟩
      | .read _ width d _ =>
        for l in List.range 64 do
          let some (.read _ _ _ a) := f l | none
          guard (a%4==0)
          for j in List.range (width/4) do
            let i := a/4+j; let cell ← lds[i]?
            guard (cell.vm != 0 && cell.vm≤counts.vmPub)
            let reg := (64*w+l)*256+d+j
            guard (regs[reg]!.2≤counts.dsDone)
            regs := regs.set! reg (cell.source,counts.ds+1)
            lds := lds.set! i {cell with ds:=counts.ds+1}
      | .matrix op =>
        let idx := matrices%64; let epoch := matrices/64
        guard (zeros==2^256-1 && op==GemmMatrix.operation idx && epoch<k/128)
        for b in [0,1] do
          let d := if b==0 then op.a else op.b; let scale := if b==0 then op.sa else op.sb
          let block := if b==0 then bx else by_; let extent := if b==0 then m else n
          let tile := if b==0 then 128*(idx/32)+64*(w/2)+16*(idx/4%4) else 128*(idx/16%2)+64*(w%2)+16*(idx%4)
          for l in List.range 64 do
            let row := 256*block+tile+l%16
            if row<extent then
              let rf := (64*w+l)*256
              for j in List.range 8 do
                let (src,wait) := regs[rf+d+j]!
                guard (wait != 0 && wait≤counts.dsDone && src==operandWord (base b) (256*block+tile) k epoch l j)
              let (src,wait) := regs[rf+scale]!
              guard (wait != 0 && wait≤counts.dsDone && src==base (2+b)+(row/16)*16*(k/8)+256*epoch+4*l)
      | _ => pure ()
    match ← stepKind with
    | (0,_) => counts := counts.step .vm | (1,_) => counts := counts.step .ds | (2,_) => matrices := matrices+1
    | (3,limit) => counts := counts.step (.waitVM limit) | (4,_) => counts := counts.step .waitDS
    | (5,_) => counts := counts.step .meet
    | (7,d) => guard (matrices==0); zeros := zeros ||| (1 <<< d)
    | _ => pure ()
  guard (waves.all List.isEmpty && matrices==64*(k/128))
  return matrices

end GemmFlow

-- Executable diagnostic, not a native_decide proof. Every lane of every
-- workgroup is visited for all four dispatch depths.
def main : IO UInt32 := do
  for m in [256,272] do
    for k in [384,512,640,1024] do
      for x in List.range ((m+255)/256) do
        for y in List.range ((m+255)/256) do
          let got := GemmFlow.route m m k x y
          IO.println s!"side={m} K={k} block=({x},{y}) wave-matrix instructions={repr got}"
          if got != some (64*(k/128)) then return 1
  -- Mutate a data operand, not a gate, descriptor, PC or expected matrix.
  let wrong := GemmFlow.entry.map fun row => if row==[0xe05d1000,0x18000008] then [0xe05d1000,0x18000009] else row
  if wrong==GemmFlow.entry || (GemmFlow.route 256 256 384 0 0 wrong).isSome then return 1
  if (GemmFlow.route 256 256 384 0 0 GemmFlow.entry (GemmMatrix.readyExitWith 0xbf800000)).isSome then return 1
  IO.println "PASS: same-size A-source and undrained-exit controls rejected"
  return 0
