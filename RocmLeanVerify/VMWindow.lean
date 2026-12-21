import Std

/-! Full-wave LDS footprint projection for a straight-line gfx950 loop body.
One ordered VM stream per wave. No inference about flat/SMEM/DS retirement. -/
namespace RocmLeanVerify.VMWindow

abbrev Bounds := Nat × Nat -- inclusive values; none means unknown
abbrev Regs := Nat → Option Bounds -- scalar, m0=124, vector=256+
private def lit (x : Nat) : Bounds := (x,x)
private def exact (a : Bounds) : Option Nat := if a.1 == a.2 then some a.1 else none

-- Variable low bits can only be ORed onto an aligned base. Otherwise lose the result.
private def bor (a b : Bounds) : Option Bounds := do
  if a.1 == a.2 && b.1 == b.2 then return lit (a.1 ||| b.1)
  let (base,off) := if a.1 == a.2 then (a,b) else (b,a)
  let k ← exact base
  guard (k % (2^(off.2.log2+1)) == 0)
  return (k+off.1,k+off.2)

theorem aligned_or (base i x : Nat) (h : x < 2^i) (a : base % 2^i = 0) : base ||| x = base+x := by
  have eq : base = (base/2^i) <<< i := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]; have := Nat.mod_add_div base (2^i); omega
  conv => lhs; rw [eq, ← Nat.shiftLeft_add_eq_or_of_lt h]
  rw [← eq]

/-- Register starts of one scaled 16×16×128 E5M2/E5M2 MFMA. Data and scale
sources are VGPRs, C and D are AGPRs; scale byte 0, no input modifiers. -/
structure MatrixOp where
  dst : Nat
  acc : Nat
  a : Nat
  b : Nat
  sa : Nat
  sb : Nat
  deriving DecidableEq, Repr

def matrixOp : List Nat → Option MatrixOp
  | [0xd3ac0000,s,m,o] => do
    guard (s < 2^18 && m/256 == 0xd3ad89 && o/2^27 == 4)
    let a := o%512; let b := o/512%512; let c := o/2^18%512
    guard (a≥256 && a≤504 && b≥256 && b≤504 && c≥256 && c≤508 && m%256≤252 && s%512≥256 && s/512≥256)
    return ⟨m%256,c-256,a-256,b-256,s%512-256,s/512-256⟩
  | _ => none

/-- LDS byte ranges are half open. PC is in bytes relative to the loop head. -/
inductive Event where
  | write (pc lo hi : Nat) | read (pc lo hi : Nat) | waitVM (limit : Nat) | drainDS | meet
  deriving DecidableEq, Repr

inductive Binary where | add | bor | xor | shl

def aluWith (literal : Nat → α) (bin : Binary → α → α → Option α)
    (w : Nat) (ws : List Nat) (r : Nat → Option α) : Option (Nat → Option α) := do
  let op := w/2^23
  let d := w/65536%128; let x := w%256; let y := w/256%256
  let n := fun i => if 128≤i && i≤192 then some (literal (i-128)) else r i
  let write := fun d v i => if i==d then v else r i
  if op == 0x16e then -- s_addk_i32, not used for a footprint unless known
    guard (ws.isEmpty && d < 102 && w%65536 < 32768)
    return write d (do bin .add (← n d) (literal (w%65536)))
  if w &&& 0xff80ff00 == 0xbe800000 then
    guard (ws.isEmpty && (d < 102 || d == 124) && x < 102)
    return write d (n x)
  if [0x102,0x10e,0x110,0x11c].contains op then -- ADD, OR, XOR, LSHL
    guard ((d < 102 || d == 124) && x < 102 && (ws.length == (if y == 255 then 1 else 0)))
    let v := do
      let a ← n x; let b ← if y == 255 then ws.head?.map literal else n y
      bin (if op==0x102 then .add else if op==0x10e then .bor else if op==0x110 then .xor else .shl) a b
    return write d v
  if w/2^25 == 18 && 128 ≤ w%512 && w%512 < 160 && ws.isEmpty then -- v_lshlrev_b32
    let k := w%512-128
    return write (256+w/2^17%256) (do bin .shl (← n (256+w/512%256)) (literal k))
  if w/2^25 == 20 || w/2^25 == 52 then -- v_or/add_u32_e32
    let a := w%512
    guard (ws.length == (if a == 255 then 1 else 0) && (a < 102 || a ≥ 255))
    let v := do
      let q ← if a == 255 then ws.head?.map literal else n a
      bin (if w/2^25==20 then .bor else .add) q (← n (256+w/512%256))
    return write (256+w/2^17%256) v
  let [lo] := ws | none
  guard ((w/256 == 0xd20000 || w/256 == 0xd20200) && lo < 2^27)
  let v := do
    let a ← n (lo%512); let b ← n (lo/512%512); let c ← n (lo/2^18%512)
    bin .bor (← bin (if w/256==0xd20200 then .bor else .shl) a b) c
  return write (256+w%256) v

private def alu := aluWith lit fun op a b => do
  let z ← match op with
    | .add => pure (a.1+b.1,a.2+b.2) | .bor => bor a b
    | .xor => pure (lit ((← exact a) ^^^ (← exact b)))
    | .shl => let k := (← exact b)%32; pure (a.1 <<< k,a.2 <<< k)
  guard (z.2<2^32); return z

/-- Unknown scalar/vector results poison later uses. DS reads kill all written
VGPRs. Only the scaled MFMA form with an accumulator destination is projected away. -/
def replay (pc : Nat) (r : Regs) : List (List Nat) → Option (List Event × Regs)
  | [] => some ([],r)
  | row :: rows => do
    let w :: ws := row | none
    let next := pc + 4*row.length
    let emit := fun e => (replay next r rows).map fun (es,r') => (e::es,r')
    if w/65536 == 0xbf84 then -- final s_cbranch_scc0 back to byte 0; path conditional
      guard (ws.isEmpty && rows.isEmpty && w%65536 ≥ 32768 && next+4*(w%65536) == 4*65536)
      return ([],r)
    if w == 0xbf8a0000 && ws.isEmpty then emit .meet
    else if w == 0xbf8cc07f && ws.isEmpty then emit .drainDS
    else if w/16 == 0xbf8c0f7 && ws.isEmpty then emit (.waitVM (w%16))
    else if w/65536 == 0xbf0b && ws.isEmpty then replay next r rows -- SCC only
    else if w == 0xd3ac0000 then
      guard ((matrixOp row).isSome)
      replay next r rows
    else if w == 0xe0511000 || w == 0xe05d1000 then -- offen, lds, zero inst offset
      let [lo] := ws | none
      guard (lo/256%256 == 0 && lo/2^21%8 == 0 && lo/2^24 < 102)
      let base ← (r 124).bind exact
      let width := if w == 0xe0511000 then 4 else 16
      guard (base%width == 0 && base+64*width ≤ 2^18)
      emit (.write pc base (base+64*width))
    else if w/65536 == 0xd86c || w/65536 == 0xd9fe then
      let [lo] := ws | none
      let d := lo/2^24; let size := if w/65536 == 0xd86c then 4 else 16
      guard (lo/256%65536 == 0 && d+size/4 ≤ 256)
      let a ← r (256+lo%256); let off := w%65536
      let r' := fun i => if 256+d ≤ i && i < 256+d+size/4 then none else r i
      let (es,out) ← replay next r' rows
      return (.read pc (a.1+off) (a.2+off+size) :: es,out)
    else replay next (← alu w ws r) rows

/-- At the wait an in-order stream has retired a prefix, possibly longer than
required. Only its last `limit` issues can still have outstanding LDS writes. -/
def suffix (xs : List α) (limit : Nat) := xs.drop (xs.length-limit)

theorem pending_subset (xs : List α) (retired limit : Nat) (waited : xs.length-retired ≤ limit) :
    ∀ x ∈ xs.drop retired, x ∈ suffix xs limit := by
  have le : xs.length-limit ≤ retired := by omega
  have eq : xs.drop retired = (suffix xs limit).drop (retired-(xs.length-limit)) := by
    simp [suffix, List.drop_drop, show xs.length-limit+(retired-(xs.length-limit)) = retired by omega]
  rw [eq]; exact fun _ h => List.mem_of_mem_drop h

theorem forget_prior (prior issued : List α) (h : limit ≤ issued.length) :
    suffix (prior ++ issued) limit = suffix issued limit := by
  unfold suffix; rw [List.length_append, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  congr 1; omega

/-- Register span occupied by `n` consecutive dwords. The DS scoreboard is a
projection: non-DS instructions cannot prove completion. Use with `replay`
to establish instruction/EXEC coverage separately. PCs in dwords. -/
def span (d n : Nat) := (2^n-1) <<< d

def pendingAtUse (pc pending : Nat) : List (List Nat) → Option (Option (Nat × Nat))
  | [] => some none
  | row :: rows => do
    let w :: ws := row | none
    let next := pc+row.length
    if row==[0xbf8cc07f] then return ← pendingAtUse next 0 rows
    if w/65536==0xd86c || w/65536==0xd9fe then
      let [lo] := ws | none
      let d := lo/2^24; let n := if w/65536==0xd86c then 1 else 4
      guard (lo/256%65536==0 && d+n≤256)
      return ← pendingAtUse next (pending ||| span d n) rows
    if w==0xd3ac0000 then
      let m ← matrixOp row
      let used := span m.a 8 ||| span m.b 8 ||| span m.sa 1 ||| span m.sb 1
      let overlap := pending &&& used
      if overlap != 0 then return some (pc,overlap)
    return ← pendingAtUse next pending rows

end RocmLeanVerify.VMWindow
