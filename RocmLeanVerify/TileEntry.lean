import RocmLeanVerify.Handoff
import RocmLeanVerify.Packets

/-! Full-EXEC, straight-line, single LDS handoff. Propagate symbolic dword origins,
not test values. SGPR and VGPR operands occupy separate halves of one register map. -/
namespace RocmLeanVerify.TileEntry

inductive Word where
  | bits (x : BitVec 32) | arg (part : Nat) | input (byte : Nat) | shared (byte : Nat)
  deriving DecidableEq
abbrev File := Nat → Option (Option Bool × Word) -- pending counter, then value

private def ready (r : File) (n : Nat) : Option Word := do
  let (none, x) ← r n | none
  return x

private def num (r : File) (n : Nat) : Option (BitVec 32) := do
  let .bits x ← ready r n | none
  return x

private def writeRegs (limit : Nat) (r : File) (d count : Nat) (pending : Option Bool) (word : Nat → Word) : Option File := do
  guard (d+count ≤ 4 || (256 ≤ d && d+count ≤ 256+limit)) -- supported descriptor register budget
  guard ((List.range count).all fun k => ((r (d+k)).bind Prod.fst).isNone)
  return fun i => if d ≤ i && i < d+count then some (pending, word (i-d)) else r i

inductive Action where
  | put (inputByte ldsByte : Nat) | store (ldsByte outputByte : Nat)
  | get (ldsByte : Nat) | load (inputByte : Nat) | event (e : Event Bool)
  deriving DecidableEq

def events (xs : List Action) := xs.map fun a => match a with
  | .put .. | .get .. => Event.issue false
  | .load .. | .store .. => Event.issue true
  | .event e => e

private def body (limit : Nat) (r : File) : List Nat → Option (List Action)
  | [0xbf810000] => some [] -- s_endpgm, no implicit skip or trailing instruction
  | [] => none
  | w :: ws => do
    if w == 0xbf8cc07f || w == 0xbf8c0f70 then
      let vm := w == 0xbf8c0f70
      let r' := fun i => (r i).map fun (p,x) => (if p == some vm then none else p, x)
      return .event (.waitZero vm) :: (← body limit r' ws)
    if w == 0xbf8a0000 then return .event .barrier :: (← body limit r ws)
    if w &&& 0xfe01fe00 == 0x7e000200 && w%512 ≥ 256 then -- v_mov_b32 VGPR
      let v ← ready r (w%512)
      return ← body limit (← writeRegs limit r (256+w/2^17%256) 1 none (fun _ => v)) ws
    if w / 2^25 == 18 || w / 2^25 == 21 then -- VOP2 inline unsigned constant
      let k := w % 512
      guard (128 ≤ k && k ≤ 192)
      let x ← num r (256 + w/512%256)
      let y := if w / 2^25 == 18 then x <<< ((k-128)%32) else x ^^^ .ofNat 32 (k-128)
      return ← body limit (← writeRegs limit r (256+w/2^17%256) 1 none (fun _ => .bits y)) ws
    if w / 2^23 == 0x160 then -- s_movk_i32; nonnegative literal subset
      guard (w%65536 < 32768 && w/65536%128 < 102)
      return ← body limit (← writeRegs limit r (w/65536%128) 1 none (fun _ => .bits (.ofNat 32 (w%65536)))) ws
    let lo :: rest := ws | none
    if w / 256 == 0xd23401 && lo / 2^27 == 3 && lo / 2^26 % 2 == 1 then
      -- v_bitop3_b32 truth table 0xc8: b & (a | c), gfx950 encoding subset.
      let a ← num r (lo%512); let b ← num r (lo/512%512); let c ← num r (lo/2^18%512)
      return ← body limit (← writeRegs limit r (256+w%256) 1 none (fun _ => .bits (b &&& (a ||| c)))) rest
    let base := 256 + lo%256
    let off := (← num r base).toNat
    let ds := w/65536 == 0xd9be || w/65536 == 0xd9fe
    let load := w == 0xdc5c8000 || w/65536 == 0xd9fe
    guard (ds || w == 0xdc5c8000 || w == 0xdc7c8000)
    let a := if ds then off + w%65536 else off
    if ds then guard (lo/65536%256 == 0 && a < 2^32)
    else
      let s := lo/65536%256
      let k := if load then 0 else 2
      guard ((← ready r s) == .arg k && (← ready r (s+1)) == .arg (k+1))
    let d := if load then lo/2^24 else lo/256%256
    guard (d ≤ 252 && (if load then lo/256%256 == 0 else lo/2^24 == 0))
    if load then
      let origin := if ds then Word.shared else Word.input
      let r' ← writeRegs limit r (256+d) 4 (some (!ds)) (fun k => origin (a+4*k))
      return (if ds then .get a else .load a) :: (← body limit r' rest)
    let x ← ready r (256+d)
    let (start, origin) ← match ds, x with
      | true, .input b => some (b, Word.input) | false, .shared b => some (b, Word.shared) | _, _ => none
    guard ((List.range 4).all fun k => ready r (256+d+k) == some (origin (start+4*k)))
    return (if ds then .put start a else .store start a) :: (← body limit r rest)

/-- The reviewed descriptor gives s[0:1]=kernarg and v0=local x; the first SMEM
loads two independent aligned base pointers (not concrete guessed addresses). -/
def run (limit : Nat) (code : List Nat) (t : Nat) : Option (List Action) := do
  let w :: 0 :: ws := code | none
  let d := w/64%128
  guard (w == 0xc00a0000 + 64*d && d%4 == 0 && d+3 < 102)
  let r := fun i => if i == 256 then some (none, Word.bits (.ofNat 32 t)) else none
  return .event (.issue false) :: (← body limit (← writeRegs limit r d 4 (some false) Word.arg) ws)

/-- The accepted memory protocol contains exactly one transfer through LDS.
Dropping synchronization actions here does not authorize it: Published is checked separately. -/
def moves (xs : List Action) := xs.filter fun a => match a with | .event _ => false | _ => true

structure Route where
  src : Nat
  put : Nat
  getByte : Nat
  dst : Nat
  deriving DecidableEq, Inhabited

def putIndex (xs : List Action) := xs.findIdx fun a => match a with | .put .. => true | _ => false
def getIndex (xs : List Action) := xs.findIdx fun a => match a with | .get .. => true | _ => false

/-- Exact memory effects, including origin consistency. Publication indices
refer to the unfiltered trace, not just the four memory accesses. -/
def route (xs : List Action) : Option Route := do
  guard (decide (Published (events xs) (putIndex xs) (getIndex xs)))
  let [.load s, .put s' p, .get g, .store g' d] := moves xs | none
  guard (s == s' && g == g')
  return ⟨s,p,g,d⟩

theorem ordered (ok : route xs = some r) (e : Execution Wave (events xs)) (w v : Wave) :
    e.complete w (putIndex xs) < e.issue v (getIndex xs) := by
  apply published_before_consume e _ w v
  by_cases h : Published (events xs) (putIndex xs) (getIndex xs)
  · exact h
  · simp [route, h, guard] at ok
    cases ok

/-- Final packet memory: arbitrary writer retirement orders on either side
of the proved handoff. Addresses here are aligned packet indices. -/
def image {n : Nat} (r : Fin n → Route) (input scratch initial : Nat → α)
    (puts stores : List (Fin n)) :=
  let lds := scatter (fun i => (r i).put/16) (fun i => input ((r i).src/16)) scratch puts
  scatter (fun i => (r i).dst/16) (fun i => lds ((r i).getByte/16)) initial stores

private theorem dense {n : Nat} (f : Fin n → α) (old : Nat → α) (order : List (Fin n)) (j : Nat) :
    scatter Fin.val f old order j = if h : j < n then
      if (⟨j,h⟩ : Fin n) ∈ order then f ⟨j,h⟩ else old j else old j := by
  induction order with
  | nil => simp [scatter]
  | cons i rest ih =>
    by_cases eq : i.val = j
    · subst j; simp [scatter, i.isLt]
    · by_cases h : j < n
      · have ne : (⟨j,h⟩ : Fin n) ≠ i := fun e => eq (congrArg Fin.val e.symm)
        simp [scatter, eq, ih, h, ne]
      · simp [scatter, eq, ih, h]

theorem image_dense {n : Nat} (r : Fin n → Route) (src get : Fin n → Fin n)
    (h : ∀ i, r i = ⟨16*(src i).val,16*i.val,16*(get i).val,16*i.val⟩)
    (input scratch initial : Nat → α) (puts stores : List (Fin n))
    (hp : ∀ i, i ∈ puts) (hs : ∀ i, i ∈ stores) (j : Nat) :
    image r input scratch initial puts stores j = if hj : j < n then
      input (src (get ⟨j,hj⟩)).val else initial j := by
  simp [image, h, Nat.mul_comm 16, dense, hp, hs]

end RocmLeanVerify.TileEntry
