import HandoffWords
import LaneWords
import RocmLeanVerify.Lane
import RocmLeanVerify.Handoff

open RocmLeanVerify RocmLeanVerify.Handoff
namespace TransposeHandoff

-- Reviewed Bytes16 live-ins, in bytes. All four waves enter with full EXEC;
-- s[2:3] enables every reader. No register is initialized by default.
def regs (pitch t : Nat) : Regs
  | 6 => some (.ofNat 32 (16*(16*pitch+t)))
  | 7 => some (.ofNat 32 (16*(pitch*(t/16)+t%16)))
  | 8 => some (.ofNat 32 (16*(pitch*(t%16)+t/16)))
  | _ => none

def run (code : List Nat) (pitch t : Nat) := replay (regs pitch t) (· == 2) (fun _ => none) code

def ops (spill put get : Nat) : List Op := [.put spill 10, .put put 10, .event .other,
  .event (.waitZero false), .event .barrier, .event .other, .event .other, .get get 10]

-- The independent contract indexes a transposed input packet, not a VGPR.
def writer (t : Nat) := 16*(t%16)+t/16

theorem decoded (pitch t : Nat) : run handoffWords pitch t = some (ops
    ((16*(16*pitch+t)) % 2^32) ((16*(pitch*(t/16)+t%16)) % 2^32)
    ((16*(pitch*(t%16)+t/16)) % 2^32)) := by rfl

-- Unique non-spill writer for each read, for every supported padded layout.
theorem owner (p t w : Nat) (hp : 16 ≤ p ∧ p ≤ 20) (ht : t < 256) (hw : w < 256) :
    (p*(w/16)+w%16 = p*(t%16)+t/16 ↔ w = writer t) ∧
    p*(t%16)+t/16 < 16*p ∧ 16*(16*p+w)+16 ≤ 16*(16*p+256) := by
  unfold writer
  have h : p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> constructor <;> (try intro _) <;> omega

theorem ordered (a b c : Nat) (e : Execution (Fin 4) (trace (ops a b c))) (w r : Fin 4) :
    e.complete w 1 < e.issue r 7 := published_before_consume e (by change Published (trace (ops 0 0 0)) 1 7; decide +kernel) w r

-- First tile, at entry+0xf0. Live-ins are shape, zero tile origins and
-- thread coordinates; neither an address, a pitch nor a predicate is supplied.
def projected (code : List Nat) (m n t : Nat) := do
  let r ← Lane.eval (fun i => (match i with
    | 2 | 8 => some 0 | 16 => some m | 17 => some n | 256 | 257 => some t
    | 259 => some (t/16) | 264 => some (t%16) | _ => none).map (fun x => .num (.ofNat 32 x))) code
  return (← Lane.bit r 0, ← Lane.bit r 2, (← Lane.number r 263).toNat, (← Lane.number r 264).toNat)

/-- Residual expression for the decoded lane window. Prove definitional
identity once with symbolic inputs rather than decoding the same 77 words
for every lane and shape. The proof term is just Eq.refl, checked by Lean. -/
private def route (m n t limit : Nat) :=
  let word := BitVec.ofNat 32
  let c := word (t%16); let r := word (t/16)
  some (((0 ||| c).slt (word n) && (0+r).slt (word m)),
    (((0 ||| c).slt (word m) && (0 ||| r).slt (word n)) && (word t).ult (word limit)),
    ((c <<< (4:Nat)) + r*320).toNat,
    ((c &&& 0xffffff) * ((320:BitVec 32) &&& 0xffffff) + (word t &&& 240)).toNat)

open Lean Elab Tactic Meta in
private theorem lowered (changed : Bool) (m n t : Nat) :
    projected (if changed then laneWords.set 9 0xb0040080 else laneWords) m n t =
      route m n t (if changed then 128 else 256) := by
  cases changed <;> run_tac
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "expected equality"
    g.assign (← mkEqRefl rhs)
    replaceMainGoal []

set_option maxHeartbeats 5000000 in
theorem predicates : ∀ shape ∈ [(16,16), (15,16), (16,15)], ∀ t : Fin 256,
    projected laneWords shape.1 shape.2 t.val = some
      (decide (t.val/16 < shape.1 ∧ t.val%16 < shape.2),
       decide (t.val%16 < shape.1 ∧ t.val/16 < shape.2),
       16*(20*(t.val/16)+t.val%16), 16*(20*(t.val%16)+t.val/16)) := by
  intro shape h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [show ∀ m n t, projected laneWords m n t = route m n t 256 from lowered false]
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem full_tile (t : Fin 256) : projected laneWords 16 16 t.val = some
    (true,true,16*(20*(t.val/16)+t.val%16),16*(20*(t.val%16)+t.val/16)) := by
  have h := predicates (16,16) (by simp) t
  have h1 : t.val / 16 < 16 := by have := t.isLt; omega
  simpa [h1, Nat.mod_lt _ (by decide : 0 < 16)] using h

-- Compose the two windows for the full tile only. Between them the first
-- iteration preserves v6:v8 and the reader pair; v6 (spill) is still a live-in.
theorem bound_handoff (t : Fin 256) : (do
    let (writes, reads, put, getByte) ← projected laneWords 16 16 t.val
    guard writes
    replay (fun i => match i with
      | 6 => (regs 20 t.val) 6 | 7 => some (.ofNat 32 put) | 8 => some (.ofNat 32 getByte) | _ => none)
      (fun i => i == 2 && reads) (fun _ => none) handoffWords) = run handoffWords 20 t.val := by
  rw [full_tile]; rfl

-- Lower only the reader participation threshold, leaving the producer full.
set_option maxHeartbeats 2000000 in
theorem half_readers : ∀ t : Fin 256, projected (laneWords.set 9 0xb0040080) 16 16 t.val = some
    (true,decide (t.val < 128),16*(20*(t.val/16)+t.val%16),16*(20*(t.val%16)+t.val/16)) := by
  simp only [show ∀ m n t, projected (laneWords.set 9 0xb0040080) m n t = route m n t 128 from lowered true]
  decide +kernel

-- Same aligned slot, wrong source: output lane 1 needs the packet of lane 16.
theorem bad_gather : run (handoffWords.set 10 0x0a000007) 20 1 =
    some (ops 5136 16 16) ∧ run handoffWords 20 1 = some (ops 5136 16 320) := by decide +kernel

theorem controls :
    (∀ code ∈ [handoffWords.set 5 0xbf8c0f70, handoffWords.set 6 0xbf800000],
      ∃ result ∈ run code 20 1, ¬ Published (trace result) 1 7) ∧
    run (handoffWords.set 7 0xbe8a2004) 20 1 = none ∧
    run (handoffWords.set 8 0xbf82ffe8) 20 1 = none := by
  constructor
  · intro code h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨_, rfl, by decide +kernel⟩
  · decide +kernel

end TransposeHandoff
