import RocmLeanVerify.AtomicBytes

/-! One finite memory judgment for ordinary byte accesses and scoped 32-bit
atomics on disjoint objects. Addresses name translated backing, not unrelated
virtual addresses. This is a memory projection (write operands already fixed),
not a justification for unverified control/data flow. -/
namespace RocmLeanVerify.Mixed
open Scoped Memory

inductive Effect where | read (size : Nat) | write (payload : List UInt8) | word (op : WordOp)
structure Event extends Atomic where
  space : Space
  effect : Effect

def Event.kind (e : Event) := match e.effect with | .word k => k | _ => .ordinary
def Event.range (e : Event) : AccessRange :=
  let (n,w,s) := match e.effect with
    | .read bytes => (bytes,false,none) | .write data => (data.length,true,none)
    | .word k => (4,k.writes,some e.scope)
  ⟨e.thread,e.space,e.addr,n,w,s⟩

abbrev Program (n : Nat) := Fin n → Event
abbrev ops (p : Program n) (i : Fin n) := (p i).toAtomic
abbrev kinds (p : Program n) (i : Fin n) := (p i).kind

def accessed (p : Program n) (i : Fin n) : Access := {site (ops p) i with space := (p i).space}

def stores (p : Program n) (h : History (Fin n)) (init : Nat → UInt32) :=
  (List.finRange n).filterMap fun i => match (p i).effect with
    | .write data => some (Write.mk (accessed p i) data)
    | .word k => if k.writes then some (wordWrite (ops p) (kinds p) h init i) else none
    | .read _ => none

structure Run (n : Nat) where
  history : History (Fin n)
  result : Fin n → Nat → Option UInt8 -- per-byte observation; none = no initialized source

/-- `shared` certifies fine-grained system backing byte by byte. Initial
atomic words must agree with the same byte memory used by ordinary loads.
An ordinary read may observe an atomic modification; an ordinary write into
an atomic object needs lifetime rules not included in this judgment. -/
structure Allowed (p : Program n) (run : Run n) (initial : Space → Nat → Option UInt8)
    (initWord : Nat → UInt32) (shared : Nat → Bool) : Prop where
  wordHistory : Scoped.Admitted (ops p) (kinds p) run.history (fun a => (List.range 4).all fun k => shared (a+k))
  wordObject : ∀ i k, (p i).effect = .word k → k.atomic ∧ (p i).space=.global ∧
    ∀ b : Fin 4, initial .global ((p i).addr+b.val) = some (wordByte (initWord (p i).addr) b.val)
  separate : ∀ i j data, (kinds p i).atomic → (p j).effect=.write data → ¬(p i).range.overlaps (p j).range
  wordRead : ∀ i, (kinds p i).reads → ∀ b : Fin 4,
    run.result i b.val = some (wordByte (run.history.preValue (ops p) (kinds p) initWord i) b.val)
  byteRead : ∀ i width, (p i).effect=.read width → ∀ k<width,
    let before := hbN (ops p) (kinds p) run.history
    let ws := stores p run.history initWord; let r := accessed p i
    match run.result i k with
      | some b => ReadsByte before ws initial r k b
      | none => initial r.space (r.addr+k) = none ∧
        ∀ w ∈ ws, (w.byte r.space (r.addr+k)).isSome → ¬before w.event r.event

/-- A possible execution and a fault-free execution are separate judgments.
Uninitialized data and conflicts are not filtered out before proving safety. -/
def Fault (p : Program n) (run : Run n) (backed : Space → Nat → Bool) (shared : Nat → Bool) :=
  (∃ i j a, ¬Scope.device.includes (p i).thread (p j).thread ∧ (p i).thread ≠ (p j).thread ∧
    (p i).space=.global ∧ (p j).space=.global ∧ (p i).addr≤a ∧ a<(p i).addr+(p i).range.bytes ∧
    (p j).addr≤a ∧ a<(p j).addr+(p j).range.bytes ∧ !shared a) ∨
  (∃ i, (p i).range.bytes=0 ∨ (p i).addr+(p i).range.bytes>2^64 ∨
    ∃ k<(p i).range.bytes, !backed (p i).space ((p i).addr+k)) ∨
  (∃ i width, (p i).effect=.read width ∧ ∃ k<width, run.result i k = none) ∨
  (∃ i j, UnorderedConflict (fun x => (p x).range) (run.history.before (ops p) (kinds p)) i j) ∨
  (∃ i g, (p i).space=.lds g ∧ ¬∃ d w l, (p i).thread=.gpu d g w l)

def Safe (p : Program n) (initial : Space → Nat → Option UInt8) (initWord : Nat → UInt32)
    (shared : Nat → Bool) (backed : Space → Nat → Bool) :=
  (∃ run, Allowed p run initial initWord shared) ∧ ∀ run, Allowed p run initial initWord shared → ¬Fault p run backed shared

end RocmLeanVerify.Mixed
