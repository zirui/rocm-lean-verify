import RocmLeanVerify.AtomicBytes
import ScopeWords

namespace ScopeLitmus
open RocmLeanVerify.Scoped RocmLeanVerify.Memory

-- Same flag sites/register roles across three binaries. SC0 has different
-- meanings on global accesses, cache controls and atomics; check each field.
private def orders (system : Bool) (ack : Nat) (release acquire : List Nat) : Option (Bool × Bool) := do
  let sc := system.toNat
  let store := 0xde708000 + sc*65536; let load := 0xde508000 + sc*65536
  let pre := [store,0x100]; let flag := [store+4,0x100]; let poll := [load+ack,0x01000000]
  let rel := release == pre++[0xe0a08000+sc*16384,0,0xbf8c0f70]++flag
  let acq := acquire == poll++[0xbf8c0f70,0xe0a48000+sc*16384,0]
  guard ((rel || release==pre++flag) && (acq || acquire==poll)); return (rel,acq)

private def ordered : List (List Nat) → Option (Bool × Bool)
  | [release,acquire,[0xdd098008,0x01000201]] => orders false 4 release acquire
  | _ => none

private def relaySite : List (List Nat) → Option Bool
  | [release,acquire,update] => do
    guard (orders false 4 release acquire == some (true,true))
    if update==[0xdd098004,0x01000201] then return true -- relaxed add-return
    guard (update==[0xde708004,0x100]); return false
  | _ => none

example : relaySite relayAddWords = some true ∧ relaySite relayStoreWords = some false ∧
    (publishWords[0]? >>= fun rel => publishWords[1]? >>= orders true 12 rel) = some (true,true) := by decide +kernel

private def op (rel acq : Bool) (scope : Scope) (i : Nat) : Atomic :=
  ⟨.gpu 0 (if i<2 then 0 else 1) 0 0,scope,if i==1 || i==2 then 4 else 0,i,i==1 && rel,i==2 && acq⟩
private def rf (i : Nat) := if i==2 then some 1 else none
private def data : Write := ⟨⟨.global,0,0,0,0⟩,[1]⟩
private def readData : Access := ⟨.global,0,1,0,3⟩
private def init (_ : Space) (_ : Nat) : Option UInt8 := some 0
private def sees (rel acq : Bool) (s : Scope) (v : UInt8) := ReadsByte (Direct (op rel acq s) rf) [data] init readData 0 v

private theorem forward (h : Direct (op rel acq s) rf i j) : i < j := by
  induction h with
  | po _ lt => exact lt
  | sync hr _ _ _ _ _ => simp [rf] at hr; obtain ⟨rfl,rfl⟩ := hr; decide
  | trans _ _ ih jh => omega

private theorem fresh (rel acq : Bool) (s : Scope) : sees rel acq s 1 := by
  apply ReadsByte.store data (by simp) rfl
  · intro h; have bad : 3 < 0 := forward h; omega
  · intro w hw; simp only [List.mem_singleton] at hw; subst w; intro _ h; have bad : 0 < 0 := forward h; omega

private theorem must_see : sees true true .device v → v = 1 := by
  apply message (op true true .device) rf data readData 1 2
  · exact .po rfl (by decide)
  · exact .po rfl (by decide)
  all_goals rfl

private theorem stale : sees false false .device 0 := by
  apply ReadsByte.initial rfl
  intro w hw; simp only [List.mem_singleton] at hw; subst w; intro _ h
  have same := no_acquire_edge _ (fun i j => rf j = some i) (by intro j; simp [op]) h
  exact (by decide : (op false false .device 0).thread ≠ (op false false .device 3).thread) same

theorem publication : ordered syncWords = some (true,true) ∧ sees true true .device 1 ∧ ¬sees true true .device 0 :=
  ⟨by decide, fresh .., fun h => (by decide : (0:UInt8) ≠ 1) (must_see h)⟩
theorem relaxed : ordered relaxedWords = some (false,false) ∧ sees false false .device 0 ∧ sees false false .device 1 :=
  ⟨by decide,stale,fresh ..⟩

-- Agent participation, not the address or equal flag value, determines whether scope includes a peer.
example : !(Scope.group.includes (op true true .group 1).thread (op true true .group 2).thread) := by decide

-- Complete per-location histories for the four message-passing actions, in
-- producer store-data/store-flag, consumer load-flag/load-data order. No SC
-- total order is required across the two addresses.
private def endpoints (host sync : Bool) (i : Fin 4) : Atomic :=
  let a := op sync sync (if host then .system else .device) i.val
  {a with thread := if host && i.val≥2 then .host 0 else a.thread}
private abbrev action := endpoints false
private def sharedWord (host : Bool) (a : Nat) := host && (a==0 || a==4)
private def kind (i : Fin 4) : WordOp := if i.val < 2 then .store 1 else .load
private def hist (freshData : Bool) : History (Fin 4) :=
  ⟨fun addr => if addr==0 then [0] else if addr==4 then [1] else [],
   fun i => if i==2 || (i==3 && freshData) then 1 else 0⟩
private def precedes (sync : Bool) (i j : Fin 4) := i.val < j.val && (sync || (i.val<2)==(j.val<2))

private theorem hbBound (host sync freshData : Bool) {i j : Fin 4}
    (h : (hist freshData).before (endpoints host sync) kind i j) : precedes sync i j := by
  apply HB.cover (fun i j => precedes sync i j = true) _ _ _ h <;>
    first | (cases host <;> cases sync <;> cases freshData <;> decide +kernel)

private theorem mp_at (host sync freshData : Bool) (ok : sync → freshData) :
    Admitted (endpoints host sync) kind (hist freshData) (sharedWord host) := by
  constructor
  · cases host <;> cases sync <;> decide
  · cases host <;> cases sync <;> decide
  · cases host <;> cases sync <;> decide
  · intro addr; dsimp only [hist]; repeat' split <;> simp
  · intro i addr
    by_cases z : addr=0
    · subst addr; exact (by decide : ∀ s f (j : Fin 4), j ∈ (hist f).order 0 ↔ (action s j).addr=0 ∧ (kind j).writes) sync freshData i
    by_cases four : addr=4
    · subst addr; exact (by decide : ∀ s f (j : Fin 4), j ∈ (hist f).order 4 ↔ (action s j).addr=4 ∧ (kind j).writes) sync freshData i
    have a : (endpoints host sync i).addr = 0 ∨ (endpoints host sync i).addr = 4 := (by decide : ∀ h s j, (endpoints h s j).addr=0 ∨ (endpoints h s j).addr=4) host sync i
    rcases a with a|a <;> simp [hist,z,four,a,Ne.symm z,Ne.symm four]
  · cases host <;> cases sync <;> cases freshData <;> decide
  · cases host <;> cases sync <;> cases freshData <;> decide
  · intro i h; have := hbBound _ _ _ h; simp [precedes] at this
  · intro i j edge
    have all : ∀ s f : Bool, (s → f) → ∀ i j : Fin 4, precedes s i j → (action s i).addr=(action s j).addr →
        (hist f).cut i + (kind i).writes.toNat ≤ (hist f).cut j := by decide +kernel
    exact fun addr _ _ => all sync freshData ok i j (hbBound _ _ _ edge) addr

theorem mp_witnesses : Admitted (action true) kind (hist true) ∧ Admitted (action false) kind (hist false) ∧
    (hist false).preValue (action false) kind (fun _ => 0) 2 = 1 ∧
    (hist false).preValue (action false) kind (fun _ => 0) 3 = 0 :=
  ⟨mp_at false _ _ id,mp_at false _ _ id,rfl,rfl⟩

theorem stale_history_forbidden (host : Bool) : ¬Admitted (endpoints host true) kind (hist false) backing := by
  intro ok
  have sw : (hist false).before (endpoints host true) kind 1 2 := by
    apply HB.sync <;> cases host <;> decide
  have edge : (hist false).before (endpoints host true) kind 0 3 := by
    apply HB.trans (j:=1) <;> first | (apply HB.po <;> cases host <;> decide) | exact HB.trans sw (by apply HB.po <;> cases host <;> decide)
  exact (by decide : ¬((hist false).cut 0 + (kind 0).writes.toNat ≤ (hist false).cut 3)) (ok.coherent _ _ edge rfl rfl rfl)

theorem system_message : Admitted (endpoints true true) kind (hist true) (sharedWord true) ∧
    ¬Admitted (endpoints true true) kind (hist false) (sharedWord true) ∧
    ¬Admitted (endpoints true true) kind (hist true) := by
  refine ⟨mp_at true _ _ id,stale_history_forbidden true,?_⟩
  intro ok; have := (ok.participants 0 3 rfl rfl).1; cases this <;> contradiction

#print axioms system_message

-- Conflicting atomic operations scoped only to their own workgroups are outside
-- the coherent fragment. This is not evidence that such a program is race-free.
example (h : History (Fin 4)) : ¬Admitted (fun i : Fin 4 => op true true .group i.val) kind h := by
  intro ok
  have inc := (ok.participants 0 3 rfl rfl).2
  exact (by decide : ¬Scope.group.includes (op true true .group 0).thread (op true true .group 3).thread) inc

-- Drop only the invalidate or change the atomic-return opcode: not the reviewed lowering.
example : ordered (syncWords.set 1 (syncWords[1]!.take 3)) = none ∧
    ordered (syncWords.set 2 [0xdc098008,0x01000201]) = none := by decide

private def increment (b : Bool) : Atomic := ⟨.gpu 0 b.toNat 0 0,.device,8,0,false,false⟩

private theorem two_order (l : List Bool) (nd : l.Nodup) (members : ∀ b : Bool, b ∈ l) :
    l=[false,true] ∨ l=[true,false] := by
  cases l with
  | nil => exact False.elim (List.not_mem_nil (members true))
  | cons x xs => cases xs with
    | nil => cases x <;> first | simpa using members true | simpa using members false
    | cons y ys => cases ys with
      | nil => cases x <;> cases y <;> simp_all
      | cons z zs => cases x <;> cases y <;> cases z <;> simp_all

-- For *any* admitted coherent history, not just an enumerated successful interleaving.
theorem returned_tickets (h : History Bool) (ok : Admitted increment (fun _ => .add 1) h) :
    let ticket := h.preValue increment (fun _ => .add 1) (fun _ => 0)
    (ticket false,ticket true) = (0,1) ∨ (ticket false,ticket true) = (1,0) := by
  have casesMO := two_order (h.order 8) (ok.distinct _) (fun b => (ok.members b 8).mpr ⟨rfl,rfl⟩)
  have pos (b : Bool) : (h.order 8)[h.cut b]? = some b := ok.modify b rfl
  have bound (b : Bool) : h.cut b ≤ (h.order 8).length := ok.validCut b
  have len : (h.order 8).length = 2 := by rcases casesMO with e|e <;> simp [e]
  let cut (b : Bool) : Fin 3 := ⟨h.cut b,by have := bound b; omega⟩
  have checkCuts : ∀ swap : Bool, ∀ i j : Fin 3, let xs := [swap,!swap]
      let val := fun n => (xs.take n).foldl (fun (v : UInt32) _ => v+1) 0
      xs[i.val]? = some false → xs[j.val]? = some true →
      (val i.val,val j.val) = (0,1) ∨ (val i.val,val j.val) = (1,0) := by decide
  rcases casesMO with e|e
  · simpa only [History.preValue,increment,WordOp.apply,e] using checkCuts false (cut false) (cut true) (e ▸ pos false) (e ▸ pos true)
  · simpa only [History.preValue,increment,WordOp.apply,e] using checkCuts true (cut false) (cut true) (e ▸ pos false) (e ▸ pos true)

private def ticketsMO (first : Bool) : History Bool :=
  ⟨fun a => if a==8 then [first,!first] else [], fun i => if i==first then 0 else 1⟩

theorem admits_both_orders (first : Bool) : Admitted increment (fun _ => .add 1) (ticketsMO first) := by
  have noEdge {i j : Bool} : ¬(ticketsMO first).before increment (fun _ => .add 1) i j := by
    intro e; exact HB.cover (fun _ _ => False) (by decide) (by cases first <;> decide) (by simp) e
  constructor
  · decide
  · decide
  · decide
  · intro a; cases first <;> by_cases h : a=8 <;> simp [ticketsMO,h]
  · intro i a; by_cases h : a=8
    · subst a; cases first <;> cases i <;> decide
    · simp [ticketsMO,h,increment,Ne.symm h]
  · cases first <;> decide
  · cases first <;> decide
  · intro i; exact noEdge
  · intro i j edge; exact False.elim (noEdge edge)

-- Producer stores data=1 then releases flag=1. A third group either adds
-- one (relaxed RMW) or stores 2 (relaxed store). Consumer acquires flag=2.
private def relayOp (i : Fin 5) : Atomic :=
  ⟨.gpu 0 (if i.val<2 then 0 else if i.val==2 then 1 else 2) 0 0,.device,
   if i==0 || i==4 then 0 else 4,i.val,i==1,i==3⟩
private def relayKind (rmw : Bool) (i : Fin 5) : WordOp :=
  if i.val<2 then .store 1 else if i==2 then (if rmw then .add 1 else .store 2) else .load
private def relayHist (fresh : Bool) : History (Fin 5) :=
  ⟨fun a => if a==4 then [1,2] else if a==0 then [0] else [],
   fun i => if i==3 then 2 else if i==2 || (i==4 && fresh) then 1 else 0⟩
private def relayBound (rmw : Bool) (i j : Fin 5) := i.val < j.val && (rmw || (relayOp i).thread==(relayOp j).thread)

private theorem relay_hb (r f : Bool) {i j : Fin 5} (edge : (relayHist f).before relayOp (relayKind r) i j) : relayBound r i j := by
  apply HB.cover (fun i j => relayBound r i j = true) _ _ _ edge <;> cases r <;> cases f <;> decide +kernel

private theorem relay_admitted (rmw fresh : Bool) (ok : rmw → fresh) : Admitted relayOp (relayKind rmw) (relayHist fresh) := by
  constructor
  · cases rmw <;> decide
  · cases rmw <;> decide
  · cases rmw <;> decide
  · intro a; dsimp only [relayHist]; repeat' split <;> simp
  · intro i a; by_cases z : a=0
    · subst a; exact (by decide : ∀ r f i, i ∈ (relayHist f).order 0 ↔ (relayOp i).addr=0 ∧ (relayKind r i).writes) rmw fresh i
    by_cases four : a=4
    · subst a; exact (by decide : ∀ r f i, i ∈ (relayHist f).order 4 ↔ (relayOp i).addr=4 ∧ (relayKind r i).writes) rmw fresh i
    have range := (by decide : ∀ i, (relayOp i).addr=0 ∨ (relayOp i).addr=4) i
    rcases range with h|h <;> simp [relayHist,z,four,h,Ne.symm z,Ne.symm four]
  · cases fresh <;> decide
  · cases rmw <;> cases fresh <;> decide
  · intro i h; have := relay_hb _ _ h; simp [relayBound] at this
  · intro i j h same _ _; exact (by decide +kernel : ∀ r f : Bool, (r → f) → ∀ i j, relayBound r i j →
      (relayOp i).addr=(relayOp j).addr → (relayHist f).cut i + (relayKind r i).writes.toNat ≤ (relayHist f).cut j)
      rmw fresh ok i j (relay_hb _ _ h) same

theorem relay : ¬Admitted relayOp (relayKind true) (relayHist false) ∧
    Admitted relayOp (relayKind true) (relayHist true) ∧ Admitted relayOp (relayKind false) (relayHist false) ∧
    (∀ r f, (relayHist f).preValue relayOp (relayKind r) (fun _ => 0) 3 = 2) := by
  refine ⟨?_,relay_admitted _ _ id,relay_admitted _ _ id,by decide⟩
  intro ok
  have sw : (relayHist false).before relayOp (relayKind true) 1 3 := .sync rfl rfl rfl rfl rfl rfl
  have edge : (relayHist false).before relayOp (relayKind true) 0 4 :=
    .trans (.po (j:=1) rfl (by decide)) (.trans sw (.po (i:=3) rfl (by decide)))
  exact (by decide : ¬((relayHist false).cut 0 + (relayKind true 0).writes.toNat ≤ (relayHist false).cut 4)) (ok.coherent _ _ edge rfl rfl rfl)

private def producer : AccessRange := ⟨.gpu 0 0 0 0,.global,16,16,true,none⟩
private def reader : AccessRange := ⟨.gpu 0 1 0 0,.global,28,4,false,none⟩
example : Conflict producer reader ∧ ¬Conflict producer {reader with addr:=32} ∧
    ¬Conflict {producer with space:=.lds 0} {reader with space:=.lds 1} := by
  simp [Conflict,AccessRange.overlaps,producer,reader]

example : let a := {producer with bytes:=4,atomic:=some .device}
          let b := {reader with addr:=16,atomic:=some .device}
          a.coAtomic b ∧ !a.coAtomic {b with atomic:=some .group} ∧ !a.coAtomic {b with bytes:=2} := by decide

-- In the nonvacuous RMW relay the returned flag word has a single source
-- (relay event 2), although its release-sequence head is producer event 1.
theorem relay_word : (relayHist true).source relayOp 3 = some 2 ∧
    ReadsWord (hbN relayOp (relayKind true) (relayHist true))
      (((relayHist true).order 4).map (wordWrite relayOp (relayKind true) (relayHist true) (fun _ => 0)))
      (fun _ _ => some 0) (site relayOp 3) (fun k => wordByte 2 k.val) :=
  ⟨rfl,preValue_bytes (relay_admitted true true id) (fun _ => 0) (fun _ _ => some 0) 3 rfl
    (by decide : ∀ k : Fin 4, some (0 : UInt8) = some (wordByte 0 k.val))⟩

#print axioms relay_word
#print axioms relay
#print axioms admits_both_orders
-- Either ticket order is legal, but both must leave the same four final bytes.
theorem final_tickets (h : History Bool) (ok : Admitted increment (fun _ => .add 1) h) :
    h.finalValue (fun _ => .add 1) (fun _ => 0) 8 = 2 := by
  have order := two_order (h.order 8) (ok.distinct _) (fun b => (ok.members b 8).mpr ⟨rfl,rfl⟩)
  rcases order with eq|eq <;> simp [History.finalValue,eq,WordOp.apply]

-- Same generic final-byte rule on a relay whose last relaxed RMW did not publish.
theorem relay_final (k : Fin 4) : FinalByte (fun i j => moStamp (relayHist true) i < moStamp (relayHist true) j)
    (((relayHist true).order 4).map (wordWrite relayOp (relayKind true) (relayHist true) (fun _ => 0)))
    .global (4+k.val) (some (wordByte 0 k.val)) value ↔ value=some (wordByte 2 k.val) :=
  finalValue_bytes (relay_admitted true true id) (fun _ => 0) 4 k

#print axioms final_tickets
#print axioms relay_final
#print axioms returned_tickets
#print axioms mp_witnesses
#print axioms stale_history_forbidden
#print axioms publication
#print axioms relaxed
end ScopeLitmus
