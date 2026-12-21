import BiasWords
import RocmLeanVerify.LoadUse

namespace ConsumerValue
open RocmLeanVerify Ingress Memory

-- The terminal instruction must read the same ready VGPR twice. We do not
-- assume that value, or need the numerical result of FMAC/MAX themselves.
private def operand (pc expected op : Nat) (s : State) (uses : List (List Nat)) (lane : Fin 64) := do
  let [word] ← uses.getLast? | none
  guard (pc==expected && word/2^25==op && word%512≥256 && word%512-256==word/512%256 && s.vmQueue.isEmpty)
  s.v (word%512-256) lane.val

-- Full native Top-K row. Stop immediately before MAX, not before the load.
private def topkAt (load : List Nat) (uses : List (List Nat)) (w : Fin 4) (l : Fin 64) (mem : Nat → Option UInt32) := do
  let s : State := {r:=fun i => match i with | 2 => some 0x1000 | 3 => some 1 | 8 => some 256 | 16 => some 0 | _ => none
                    v:=fun i lane => if i==0 then some (64*w.val+lane) else none,readVM:=some mem}
  let (pc,_,out) ← run (fun _ => none) 0x100 0 s (topkSetup++[load]++uses.dropLast)
  operand pc 0x198 11 out uses l

private abbrev topkOperand := topkAt (topk.drop 2) topkUses

private def addr (w : Fin 4) (l : Fin 64) := 0x100001000+4*(64*w.val+l.val)

-- Compute the finite register-routing table with memory left symbolic. The
-- proof term is reflexivity, checked by the kernel; no native-decide axiom.
open Lean Elab Tactic Meta in
local elab "table_rfl" : tactic => do
  let g ← getMainGoal
  let some (_,_,rhs) := (← g.getType).eq? | throwError "expected table equality"
  g.assign (← mkEqRefl rhs)
  replaceMainGoal []

set_option maxRecDepth 16384 in
private theorem table (mem : Nat → Option UInt32) :
    (List.ofFn fun w : Fin 4 => List.ofFn fun l : Fin 64 => topkOperand w l mem) =
    (List.ofFn fun w : Fin 4 => List.ofFn fun l : Fin 64 => (mem (addr w l)).map UInt32.toNat) := by table_rfl

theorem topk_register (mem : Nat → Option UInt32) (w : Fin 4) (l : Fin 64) :
    topkOperand w l mem = (mem (addr w l)).map UInt32.toNat := by
  have row := congrArg (fun (xs : List (List (Option Nat))) => xs[w.val]?.bind (fun ys => ys[l.val]?)) (table mem)
  simpa only [List.getElem?_ofFn,dif_pos w.isLt,dif_pos l.isLt,Option.bind_some,Option.some.injEq] using row

private def rmsRun (row : Fin 2) (w : Fin 16) (mem : Nat → Option UInt32) (tail : List (List Nat)) :=
  let args := fun i => match i with
    | 0 => some 0xfffff000 | 4 => some 1 | 24 => some 1025 | 28 => some 0 | 52 => some (1024+2^16) | _ => none
  let s : State := {r:=fun i => if i==2 then some row.val else none,
                    v:=fun i lane => if i==0 then some (64*w.val+lane) else none,readVM:=some mem}
  run args 0 0 s (rmsSetup++[rms]++tail)

private def rmsOperand (r w l mem) := do
  let (pc,_,out) ← rmsRun r w mem rmsUses.dropLast
  operand pc 0xa4 59 out rmsUses l

-- Locate the outstanding address just before the draining instruction. This
-- is a projection of the full run with the *same* arbitrary memory function.
private def sources (r w) (l : Fin 64) (mem : Nat → Option UInt32) := do
  let (pc,_,out) ← rmsRun r w mem (rmsUses.take 4)
  let [p] := out.vmQueue | none
  guard (!out.halted && pc==0xa0 && p.dest==2 && p.count==1)
  return (← out.readVM,← p.address l)

private def rmsAddr (r : Fin 2) (w : Fin 16) (l : Fin 64) := 0x1fffff000+4100*r.val+4*(64*w.val+l.val)

private def grid (f : Fin 2 → Fin 16 → Fin 64 → α) := List.ofFn fun r => List.ofFn fun w => List.ofFn (f r w)
private theorem cell (eq : grid f=grid g) (r w l) : f r w l=g r w l := by
  have item := congrArg (fun xs : List (List (List _)) => xs[r.val]?.bind (fun ys => ys[w.val]?.bind (fun zs => zs[l.val]?))) eq
  simpa only [grid,List.getElem?_ofFn,dif_pos r.isLt,dif_pos w.isLt,dif_pos l.isLt,Option.bind_some,Option.some.injEq] using item

set_option maxRecDepth 32768 in
private theorem rmsTable (mem : Nat → Option UInt32) :
    grid (fun r w l => let src := sources r w l mem
      (src.any (fun (_,a) => a==rmsAddr r w l),src.map Prod.fst,rmsOperand r w l mem)) =
    grid (fun r w l => (true,some mem,(sources r w l mem).bind fun (f,a) => (f a).map UInt32.toNat)) := by table_rfl

theorem rms_register (mem : Nat → Option UInt32) (r : Fin 2) (w : Fin 16) (l : Fin 64) :
    rmsOperand r w l mem = (mem (rmsAddr r w l)).map UInt32.toNat := by
  have facts := cell (rmsTable mem) r w l
  cases h : sources r w l mem with
  | none => simp [h] at facts
  | some pair =>
    obtain ⟨f,a⟩ := pair
    simp only [h,Option.any_some,Option.map_some,Option.bind_some,Prod.mk.injEq,beq_iff_eq,Option.some.injEq] at facts
    obtain ⟨rfl,rfl,ok⟩ := facts
    exact ok

-- The register equality above quantifies over every memory implementation.
-- Taking its little-endian backed-byte instance connects both native consumers
-- to the same reads-from rule as LDS and scoped atomics.
private def Delivery (get : (Nat → Option UInt32) → Option Nat) (a wave : Nat) (lane : Fin 64) :=
  ∀ init before (writes : List Write) stamp (x : UInt32),
    (∀ k : Fin 4, init .global (a+k.val)=some (wordByte x k.val)) →
    (∀ w ∈ writes, ∀ k : Fin 4, w.byte .global (a+k.val)=none) →
    get (load32 init .global)=some x.toNat ∧ ∀ bytes, ReadsWord before writes init ⟨.global,a,wave,lane,stamp⟩ bytes ↔
      bytes=fun k => wordByte x k.val

private theorem delivery {operandAt : (Nat → Option UInt32) → Option Nat}
    (read : ∀ mem, operandAt mem=(mem a).map UInt32.toNat) : Delivery operandAt a wave lane := by
  intro init before writes stamp x backed frame
  exact ⟨by rw [read,load_backed backed]; rfl,fun bytes => immutable_word _ _ _ _ _ bytes backed frame⟩

theorem topk_bytes (w l) : Delivery (topkOperand w l) (addr w l) w.val l := delivery (fun m => topk_register m w l)
theorem rms_bytes (r w l) : Delivery (rmsOperand r w l) (rmsAddr r w l) w.val l := delivery (fun m => rms_register m r w l)

-- Change only the raw-buffer displacement or the wait. One valid load now
-- delivers a different word; one live source is still pending and is rejected.
example : topkAt ((topk.drop 2).set 0 0xe0501004) topkUses 0 1 (fun a => some (.ofNat (a/4))) =
    some ((0x100001000+8)/4) ∧ topkAt (topk.drop 2) (topkUses.set 16 [0xbf8c0f71]) 0 1 (fun _ => some 42) = none := by decide +kernel

#print axioms rms_bytes
#print axioms topk_bytes
#print axioms rms_register
#print axioms topk_register

end ConsumerValue
