import ReadOffset
import RocmLeanVerify.LoadUse
import RocmLeanVerify.Memory
import RocmLeanVerify.Ingress
import BiasWords
import StridedView

open StridedView

-- Relative to the reviewed SRD base. A failed spec and failed replay never count as agreement.
private def reads (ws : List Nat) (pred srd stride : Nat) (i : Fin 64) (colReg := 2) :=
  (fp32Address 0 (256*stride) stride i).any fun a => ReadOffset.replay colReg i.val pred ws == some (srd,a)

theorem bias_layout : ∀ i : Fin 64,
    reads plain 18 8 1 i ∧ reads fused 10 12 1 i ∧
    (reads plain 18 8 2 i ↔ i.val = 0) ∧ (reads fused 10 12 2 i ↔ i.val = 0) := by
  unfold reads
  decide +kernel

-- Same bias contract at the FP32 bias read of the quantized-output variant.
theorem quant_bias : ∀ i : Fin 64, reads quantNorm 20 8 1 i 5 ∧ (reads quantNorm 20 8 2 i 5 ↔ i.val = 0) := by
  unfold reads
  decide +kernel

#print axioms quant_bias

-- A different shift changes the required layout; a branch cannot be skipped.
example : ReadOffset.replay 2 1 18 (plain.set 0 0x24040483) = some (8, 8) ∧
    ReadOffset.replay 2 1 18 (plain.set 1 0xbf820000) = none := by decide +kernel

-- The address-producing instruction blocks the full window, for any input.
-- The suffix only identifies the SRD and offset operand; it does not prove v1 = 4*i.
theorem topk_window (col : Nat) : ReadOffset.replay 2 col 0 topk = none := by rfl

theorem topk_load (byteOffset : Nat) :
    ReadOffset.replay 1 byteOffset 0 (topk.drop 2) = some (0, byteOffset) := by rfl

open RocmLeanVerify.Ingress

-- V5 preload at +0x100: X = 0x1_00001000, stride_xm = 256, workgroup X in s16.
-- Unknown arguments are not needed for the first read.
private def firstXRead (setup : List (List Nat)) (load : List Nat) (row wave : Nat) (lane : Fin 64) : Option Nat := do
  let entry : State := {
    r := fun i => match i with | 2 => some 0x1000 | 3 => some 1 | 8 => some 256 | 16 => some row | _ => none
    v := fun i l => if i == 0 then some (64*wave+l) else none }
  let (pc, _, s) ← run (fun _ => none) 0x100 0 entry setup
  guard (pc == 0x13c)
  dwordAddress s lane load

theorem topk_input : ∀ w : Fin 4, ∀ l : Fin 64,
    (fp32Address 0x100001000 1024 1 ⟨64*w.val+l.val, by omega⟩ (n := 256)).any
      (fun a => firstXRead topkSetup (topk.drop 2) 0 w.val l == some a) = true := by
  decide +kernel

-- A nonzero workgroup exercises the row term; changing the ISA shift changes the read.
example : firstXRead topkSetup (topk.drop 2) 1 0 1 = some (0x100001000 + 4*257) ∧
    firstXRead (topkSetup.set 9 [0xd1fe0001,0x020c1102]) (topk.drop 2) 1 0 1 = some (0x100001000 + 8*257) ∧
    firstXRead (topkSetup.set 9 [0xd1fe0001,0x12081102]) (topk.drop 2) 0 0 1 = none := by
  decide +kernel

-- Even supplying the offset cannot make a ushort read satisfy the dword profile.
theorem swiglu_width (off : Nat) : swiglu = [0xe0481000,0x80050303] ∧
    ReadOffset.replay 3 off 0 swiglu = none := by exact ⟨rfl,rfl⟩

-- FP32 and an in-domain logical layout are insufficient: this is GLOBAL, not MUBUF.
theorem rms_global (col : Nat) : rms = [0xdc508000,0x027f0004] ∧
    ReadOffset.replay 4 col 0 rms = none := ⟨rfl,rfl⟩

-- Two contiguous rows of 1025 FP32s select UNROLL=1 in the native launcher.
-- The second row crosses a low-dword carry. Only caller/dispatch inputs are known.
private def rmsWave (setup : List (List Nat)) (row wave cols : Nat) (fullOnly := true) : Option State := do
  let args := fun i => match i with
    | 0 => some 0xfffff000 | 4 => some 1 | 24 => some cols | 28 => some 0
    | 52 => some (1024 + 2^16) | _ => none -- packed blockDim.x/y
  let entry : State := { r := fun i => if i==2 then some row else none
                         v := fun i lane => if i==0 then some (64*wave+lane) else none }
  let (pc,_,s) ← runRows fullOnly args 0 0 entry setup
  guard (pc == 0x80)
  return s

theorem rms_first_read : ∀ row : Fin 2, ∀ wave : Fin 16,
    (rmsWave rmsSetup row wave 1025).any (fun s => (List.finRange 64).all fun lane =>
      let col := 64*wave.val+lane.val
      (fp32Address (0x1fffff000 + 4100*row.val) 4100 1 (⟨col,by dsimp [col]; omega⟩ : Fin 1025)).any
        (fun a => dwordAddress s lane rms == some a)) := by decide +kernel

theorem rms_divergent : (rmsWave rmsSetup 0 0 17 false).any (fun s =>
    s.exec == 0x1ffff && (List.finRange 64).all fun l =>
      dwordAddress s l rms == (if l.val<17 then some (0x1fffff000 + 4*l.val) else none)) ∧
    (rmsWave rmsSetup 0 1 17 false).isNone := by decide +kernel

#print axioms rms_divergent

-- An address-generator mutation changes an in-bounds read. A partially active
-- wave must not be treated as full, and a changed memory opcode cannot pass.
example : ((rmsWave (rmsSetup.set 19 [0x24040081]) 1 0 1025).bind (fun s => dwordAddress s 2 rms)) =
      some (0x1fffff000 + 4100 + 4) ∧
    (rmsWave rmsSetup 0 0 17).isNone ∧
    ((rmsWave rmsSetup 0 0 1025).bind (fun s => dwordAddress s 0 (rms.set 0 0xdc5c8000))) = none := by decide +kernel

open RocmLeanVerify RocmLeanVerify.Memory

-- The independently specified address is backed, and no store overlaps these
-- four bytes. Readiness is derived from the *binary* continuation, not a live-in.
private def Delivered (address view : Option Nat) (load : List Nat) (tail : List (List Nat)) (wave : Nat) (lane : Fin 64) :=
  ∃ a ops, address = some a ∧ view = some a ∧ LoadUse.project load tail = some ops ∧
    Nonempty (Execution Nat ops) ∧ ∀ (e : Execution Nat ops), e.complete wave 0 < e.issue wave (ops.length-1) ∧
    ∀ (before : Nat → Nat → Prop) (writes : List Write) (mem : Space → Nat → Option UInt8) (stamp : Nat)
      (input value : Fin 4 → UInt8),
      (∀ i : Fin 4, mem .global (a+i.val) = some (input i)) →
      (∀ w ∈ writes, ∀ i : Fin 4, w.byte .global (a+i.val) = none) →
      (ReadsWord before writes mem ⟨.global,a,wave,lane,stamp⟩ value ↔ value = input)

private theorem delivered (address view : Option Nat) (addr : view.any (fun a => address == some a))
    (cert : LoadUse.project load tail = some ops) (ready : Ready ops 0 (ops.length-1)) : Delivered address view load tail wave lane := by
  cases view with
  | none => contradiction
  | some a =>
    have bound : address = some a := by simpa using addr
    refine ⟨a,ops,bound,rfl,cert,⟨lockstep Nat ops⟩,fun e => ⟨ready_before_consume e ready wave,?_⟩⟩
    intro before writes mem stamp xs ys h frame
    exact immutable_word before writes mem ⟨.global,a,wave,lane,stamp⟩ xs ys h frame

private def useEvents (wait rest : Nat) : List (Event Bool) :=
  [.issue true] ++ List.replicate wait .other ++ [.waitZero true] ++ List.replicate rest .other

theorem topk_delivered (w : Fin 4) (l : Fin 64) : Delivered (firstXRead topkSetup (topk.drop 2) 0 w l)
    (fp32Address 0x100001000 1024 1 (⟨64*w.val+l.val,by omega⟩ : Fin 256)) (topk.drop 2) topkUses w l := by
  apply delivered _ _ (topk_input w l) (ops:=useEvents 16 2) <;> decide +kernel

theorem rms_delivered (row : Fin 2) (w : Fin 16) (l : Fin 64) : Delivered
    ((rmsWave rmsSetup row w 1025).bind (fun s => dwordAddress s l rms))
    (fp32Address (0x1fffff000+4100*row.val) 4100 1 (⟨64*w.val+l.val,by omega⟩ : Fin 1025)) rms rmsUses w l := by
  refine delivered _ _ ?_ (ops:=useEvents 4 1) (by decide +kernel) (by decide +kernel)
  have h := rms_first_read row w
  cases hs : rmsWave rmsSetup row w 1025 with
  | none => simp [hs] at h
  | some s => simp only [hs,Option.any_some,List.all_eq_true] at h; exact h l ((by decide +kernel : ∀ q : Fin 64, q ∈ List.finRange 64) l)

-- A nonzero wait, a destination clobber, or consumption before the wait cannot certify readiness.
example : LoadUse.project rms (rmsUses.set 4 [0xbf8c0f71]) = none ∧
    LoadUse.project (topk.drop 2) (topkUses.set 0 [0x7e080280]) = none ∧
    LoadUse.project (topk.drop 2) (topkUses.set 0 [0x7e000304]) = none := by decide +kernel

-- The older AITER ELF has identical address setup but a different scheduled
-- continuation. Changing either the load source or the VM wait is discriminating.
theorem older_delivered (w : Fin 4) (l : Fin 64) : Delivered (firstXRead olderSetup (older.drop 2) 0 w l)
    (fp32Address 0x100001000 1024 1 (⟨64*w.val+l.val,by omega⟩ : Fin 256)) (older.drop 2) olderUses w l := by
  apply delivered _ _ (topk_input w l) (ops:=useEvents 15 2) <;> decide +kernel

example : olderSetup=topkSetup ∧ older=topk ∧ olderUses≠topkUses ∧
    firstXRead olderSetup ((older.drop 2).set 0 0xe0501004) 0 0 1 = some (0x100001000+8) := by decide +kernel
example : LoadUse.project (older.drop 2) (olderUses.set 15 [0xbf8c0f71]) = none := by decide +kernel

private def residualFirst (w : Fin 8) :=
  let r := fun i => match i with | 2 => some 0x1000 | 3 => some 1 | 14|15 => some 4096 | 16 => some 0 | _ => none
  run (fun _ => none) 0x100 0 {r:=r,v:=fun i l => if i==0 then some (64*w.val+l) else none} residualSetup

theorem residual_blocker : (∀ w : Fin 8, (residualFirst w).any (fun (pc,_,s) => pc==0x158 &&
    (List.finRange 64).all (fun l => s.v 10 l.val == some (16*(64*w.val+l.val))))) ∧
    residual=[0xe05c1000,0x8005020a] ∧ dwordDest residual=none := by decide +kernel

#print axioms older_delivered
#print axioms residual_blocker
#print axioms rms_delivered
#print axioms topk_delivered
#print axioms rms_first_read
#print axioms rms_global
#print axioms swiglu_width
#print axioms topk_input
#print axioms bias_layout
#print axioms topk_window
#print axioms topk_load
