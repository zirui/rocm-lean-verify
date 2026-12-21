import GemmFlow
import RocmLeanVerify.Offset

/-! Compress a whole wave address into a uniform base and a checked lane
pattern. ALU and packet rules do not know the matrix layout. -/
namespace GemmPackets
open RocmLeanVerify Offset

-- 0,1: DS data halves; 2: linear widened scales; 3,4: global data halves.
def laneOffset (k : Nat) (l : Fin 64) (tag : Nat) :=
  if tag<2 then GemmMatrix.slot l tag else if tag==2 then 4*l.val else
  let (row,depth) := GemmMatrix.packetIndex (tag-3) l
  row*k+depth

def bits (tag : Nat) := if tag<2 then 11 else if tag==2 then 8 else 14
def atom (tag : Nat) := Form.lane 0 tag (bits tag)

def seed (s : Ingress.State) (k w : Nat) : Option Regs := do
  let v := [(2,Form.const (w/2)),(4,atom 0),(5,atom 1),(6,.const (w%2)),(7,atom 2),
            (8,atom 3),(9,atom 4),(11,.const (1024*(w%2))),(12,.const (8192*(w/2))),
            (13,.const (1024*(w/2))),(14,.const (2+w%2))]
  guard (v.all (fun (i,e) => (List.finRange 64).all fun l => s.v i l == some (e.eval (laneOffset k) l)))
  return fun i => if i<256 then (s.r i).map Form.const else v.lookup (i-256)

private def pre (k : Nat) (f : Nat → Option Ingress.Act) : Option (Option Packet) := do
  match ← f 0 with
  | .fill pc width m d (some off) (some (desc,v)) =>
    let tag := if width==16 then 3+(m/1024%2) else 2
    let soff := off-v
    guard ((List.finRange 64).all fun l =>
      let a := laneOffset k l tag
      f l == some (.fill pc width m d (some (soff+a)) (some (desc,a))))
    return some (.put width m d soff (atom tag) [desc.base%2^32,desc.base/2^32,desc.records,desc.control])
  | .read pc width d a =>
    let tag := if width==16 then d/4%2 else 2
    let bias := a-laneOffset k 0 tag
    guard ((List.finRange 64).all fun l => f l == some (.read pc width d (bias+laneOffset k l tag)))
    return some (.get width d (.lane bias tag (bits tag)))
  | .vm0 => return some (.waitVM 0) | .lg0 => return some .waitDS | .barrier => return some .meet
  | .zero .. | .first .. => return none | _ => none

def start (m k x y w : Nat) : Option (List Packet × Regs) := do
  let (pc,prefixEvents,s) ← GemmFlow.launch m m k x y w
  let count := k/128-3
  guard (pc==(if count==0 then 0x1b7c else 0x12f4))
  let zeroed := prefixEvents.filterMap fun f => match f 0 with | some (.zero acc) => some acc | _ => none
  guard (zeroed==List.range 256)
  return ((← prefixEvents.mapM (pre k)).reduceOption,← seed s k w)

/-- The emitter may propose a finite register snapshot, but cannot constrain
unlisted architectural slots. Beyond the checked register range retain the
original partial function verbatim rather than assuming unknown values. -/
def cutRegs (original : Option (List Packet × Regs)) (snapshot : List (Nat × Form)) : Regs := fun i =>
  if i<512 then snapshot.lookup i else original.bind fun (_,r) => r i

theorem cut_exact (checked : original.any (fun (es,r) => es==packets && (List.range 512).all (fun i => r i == snapshot.lookup i))) :
    original = some (packets,cutRegs original snapshot) := by
  cases original with
  | none => simp at checked
  | some pair =>
    obtain ⟨es,r⟩ := pair
    simp only [Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
    obtain ⟨rfl,regs⟩ := checked
    congr 2; funext i; by_cases low : i<512
    · simpa [cutRegs,low] using regs i (List.mem_range.mpr low)
    · simp [cutRegs,low]

def stream (m k x y w : Nat) : Option (List Packet) := do
  let (prefixPackets,regs) ← start m k x y w
  let count := k/128-3
  let mut events := prefixPackets; let mut r := regs
  for i in List.range count do
    let (es,out) ← replay r guardedWords
    guard (out 36 == some (.const count) && out 41 == some (.const (i+1)) &&
      es.getLast? == some (.latch ((guardedWords.map List.length).sum)))
    events := events++es; r := out
  let (es,_) ← replay r (GemmMatrix.readyExit.drop (if count==0 then 1 else 0))
  return events++es

private def limit (width h k : Nat) := if width==16 then (8*h+7)*k+128 else 256

private theorem chunks : ∀ l : Fin 64, ∀ h : Fin 2,
    (GemmMatrix.packetIndex h l).1 ≤ 8*h.val+7 ∧ (GemmMatrix.packetIndex h l).2+16 ≤ 128 := by decide +kernel

theorem fill_bound (k : Nat) (l : Fin 64) (h : Fin 2) :
    laneOffset k l (3+h.val)+16 ≤ limit 16 h k := by
  have ⟨a,b⟩ := chunks l h
  have le := Nat.add_le_add (Nat.mul_le_mul_right k a) b
  rw [← Nat.add_assoc] at le
  rcases h with ⟨h,hh⟩; have cases : h=0 ∨ h=1 := by omega
  rcases cases with rfl|rfl <;> exact le

private theorem slots : ∀ l : Fin 64, ∀ h : Fin 2, GemmMatrix.slot l h < 2048 := by decide +kernel

theorem at_lane (k : Nat) (hk : k≤1024) (l : Fin 64) (t : Fin 5) (bias : Nat) :
    (Form.lane bias t (bits t)).eval (laneOffset k) l = bias+laneOffset k l t := by
  have h := t.isLt; have hl := l.isLt
  have small : laneOffset k l t < 2^(bits t) := by
    rcases t with ⟨i,hi⟩
    have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · exact slots l 0
    · exact slots l 1
    · change 4*l.val<256; omega
    · have f := fill_bound k l 0; change laneOffset k l 3+16≤7*k+128 at f
      change laneOffset k l 3<16384; omega
    · have f := fill_bound k l 1; change laneOffset k l 4+16≤15*k+128 at f
      change laneOffset k l 4<16384; omega
  exact congrArg (bias+·) (Nat.mod_eq_of_lt small)

structure Slice where
  arg : Nat
  row : Nat
  epoch : Nat
  deriving DecidableEq, Inhabited, Repr
structure Cell where
  value : Slice
  writer : Nat := 0
  vm : Nat := 0
  ds : Nat := 0
  deriving Inhabited, DecidableEq, Repr

structure Snap where
  lds : Array Cell := Array.replicate 192 default
  regs : Array (Array (Slice × Nat × Nat)) := Array.replicate 4 (Array.replicate 48 default)
  clocks : Retirement.Count := {}
  matrices : Nat := 0
  deriving Inhabited, DecidableEq, Repr

def key (d : Nat) := if d<128 then d-112 else 16+(d-128)/4

def origin (x y w i b : Nat) := if b==0 then 256*x+128*(i/32)+64*(w/2)+16*(i/4%4)
  else 256*y+128*(i/16%2)+64*(w%2)+16*(i%4)

def operand (state : Snap) (w b t : Nat) (op : VMWindow.MatrixOp) :=
  let d := if t==2 then (if b==0 then op.sa else op.sb) else (if b==0 then op.a else op.b)+4*t
  state.regs[w]![(key d)]!

def accepts (s : Snap) (x y w : Nat) (op : VMWindow.MatrixOp) :=
  let i := s.matrices%64; let epoch := s.matrices/64
  op==GemmMatrix.operation i && (List.range 2).all fun b => (List.range 3).all fun t =>
    let (v,tag,ds) := operand s w b t op
    ds != 0 && ds≤s.clocks.dsDone && t==tag && v==⟨if t==2 then 2+b else b,origin x y w i b,epoch⟩

theorem delivered (h : accepts s x y w op = true) (b : Fin 2) (t : Fin 3) :
    (operand s w b t op).1 = ⟨if t.val==2 then 2+b.val else b.val,origin x y w (s.matrices%64) b,s.matrices/64⟩ := by
  have h1 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 b.val (List.mem_range.mpr b.isLt)
  have h2 := List.all_eq_true.mp h1 t.val (List.mem_range.mpr t.isLt)
  exact eq_of_beq (Bool.and_eq_true_iff.mp h2).2

-- Interpret an actual stored generation via the direct-load writer lane and
-- byte in its 16B packet; this does not index the mathematical matrix.
def physicalByte (s : Slice) (k : Nat) (axis : Fin 16) (depth : Fin 128) :=
  let l := axis.val+16*(depth.val%64/16); let j := 16*(depth.val/64)+depth.val%16
  let addr := GemmMatrix.slot l (j/16)+j%16
  let (r,d) := GemmMatrix.packetIndex (addr/1024) (addr/16%64)
  GemmFlow.base s.arg+(s.row+r)*k+128*s.epoch+d+addr%16

theorem physical_eq (s : Slice) (k : Nat) (axis : Fin 16) (depth : Fin 128) :
    physicalByte s k axis depth = GemmFlow.base s.arg+(s.row+axis.val)*k+128*s.epoch+depth.val := by
  let l : Fin 64 := ⟨axis.val+16*(depth.val%64/16),by have := axis.isLt; omega⟩
  let j : Fin 32 := ⟨16*(depth.val/64)+depth.val%16,by have := depth.isLt; omega⟩
  have eq := GemmMatrix.packet_to_operand s.row k s.epoch l j
  have row : l.val%16=axis.val := by dsimp [l]; have := axis.isLt; omega
  have dep : 16*(l.val/16+4*(j.val/16))+j.val%16=depth.val := by dsimp [l,j]; have := axis.isLt; omega
  rw [row] at eq; simp only [Nat.add_assoc] at eq
  unfold physicalByte; change GemmFlow.base s.arg+_+128*s.epoch+_+_ = _
  simp only [Nat.add_assoc]; congr 1
  change _ = (s.row+axis.val)*k+(128*s.epoch+depth.val)
  rw [dep] at eq; exact eq

-- One cell per full wave refill. A b128 gather may touch both 1-KiB
-- halves: require the same logical generation in both, and protect both.
def memory (m k x y : Nat) (state : Snap) (frame : Array Packet) : Option Snap := do
    let mut lds := state.lds; let mut regs := state.regs; let clocks := state.clocks
    let mut kinds : Option Retirement.Op := none
    for w in List.range 4 do
      let p ← frame[w]?
      let clock : Retirement.Op := match p with
        | .put .. => .vm | .get .. => .ds | .waitVM n => .waitVM n | .waitDS => .waitDS | .meet => .meet | _ => .other
      guard (kinds.all (·==clock)); kinds := some clock
      match p with
      | .put width dst res soff v desc =>
        let sc := width==4; let side := if sc then (dst-131072)/8192 else dst/65536
        let unit := 64*width; let half := if sc then 0 else dst/unit%2
        let group := if sc then (dst-131072)/256 else dst/2048
        let localRow := 16*(group%16); let origin := 256*(if side==0 then x else y)
        let stride := if sc then k/8 else k; let epochBytes := if sc then 256 else 128
        let epoch := (soff-localRow*stride)/epochBytes
        let arg := side+(if sc then 2 else 0); let base := GemmFlow.base arg+origin*stride
        let records := (m-origin)*stride; let backing := (((m+255)/256)*256-origin)*stride
        let maxEnd := limit width half k
        guard ((sc || width==16) && side<2 && (if sc then dst≥131072 else true) && dst%unit==0 &&
          res==8*side+(if sc then 4 else 0) && v==atom (if sc then 2 else 3+half) &&
          desc==[base%2^32,base/2^32,records,0x20000] && maxEnd≤records && soff+maxEnd≤backing && base+backing≤2^48 &&
          epoch<k/128 && soff==localRow*stride+epoch*epochBytes)
        let index := if sc then 128+group else dst/1024
        let old ← lds[index]?; guard (old.ds≤clocks.dsPub && (old.writer==w || old.vm≤clocks.vmPub))
        lds := lds.set! index ⟨⟨arg,origin+localRow,epoch⟩,w,clocks.vm+1,old.ds⟩
      | .get width d (.lane bias tag n) =>
        let sc := width==4; let unit := if sc then 256 else 2048
        guard ((sc || width==16) && d+width/4≤256 && n==bits tag && bias%unit==0 && (if sc then tag==2 && d≥112 && d<128 && bias≥131072
          else tag<2 && d%4==0 && d≥128 && bias<131072))
        let i := if sc then 128+(bias-131072)/256 else bias/1024
        let cell ← lds[i]?
        for j in List.range (if sc then 1 else 2) do
          let c ← lds[i+j]?; guard (c.vm != 0 && c.vm≤clocks.vmPub && c.value==cell.value)
          lds := lds.set! (i+j) {c with ds:=clocks.ds+1}
        guard (regs[w]![(key d)]!.2.2≤clocks.dsDone)
        regs := regs.modify w fun bank => bank.set! (key d) (cell.value,tag,clocks.ds+1)
      | .get .. => none
      | .mat .. => none
      | _ => pure ()
    return {state with lds,regs,clocks:=clocks.step (← kinds)}

def issue (m k x y : Nat) (s : Snap) (frame : Array Packet) : Option Snap := do
  guard (frame.size==4)
  if frame[0]?.any (fun p => match p with | .mat .. => true | _ => false) then
    guard ((List.range 4).all fun w => match frame[w]? with | some (.mat op) => accepts s x y w op | _ => false)
    return {s with matrices:=s.matrices+1}
  let next ← memory m k x y s frame
  return {next with matrices:=s.matrices}

def batch (m k x y : Nat) (s : Snap) (frames : List (Array Packet)) : Option Snap := do
  guard ([256,272].contains m && [384,512,640,1024].contains k && 256*x<m && 256*y<m)
  frames.foldlM (issue m k x y) s

abbrev Block := List (Array Packet)
def projection (blocks : List Block) (w : Nat) := blocks.flatMap fun b => b.filterMap (·[w]?)

-- Witnesses contain data only: bind all four ELF streams, chain all packet
-- transitions from empty LDS/registers, and reach exactly the required K.
def Certified (m k x y : Nat) : Prop := ∃ (blocks : List Block) (s : Snap),
    (∀ w : Fin 4, stream m k x y w = some (projection blocks w)) ∧
    (∀ w : Fin 4, (GemmFlow.wave m m k x y w).map (fun (_,r) => GemmFlow.outputInputs m m x y w r) = some true) ∧
    blocks.foldlM (batch m k x y) {} = some s ∧ s.matrices=64*(k/128)

theorem link (h : batch m k x y s b = some t) (hs : bs.foldlM (batch m k x y) t = some last) :
    (b::bs).foldlM (batch m k x y) s = some last := by simp [List.foldlM_cons,h,hs]

theorem four (P : Fin 4 → Prop) (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  rcases i with ⟨i,hi⟩; have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> first | exact a | exact b | exact c | exact d

def frames (m k x y : Nat) : Option Block := do
  let mut waves := (← (List.range 4).mapM (stream m k x y)).toArray
  let mut acc := []
  for _ in List.range waves[0]!.length do
    acc := (← waves.mapM List.head?)::acc; waves := waves.map (·.drop 1)
  guard (waves.all List.isEmpty); return acc.reverse

end GemmPackets
