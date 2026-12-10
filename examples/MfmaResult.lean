import MfmaProfile

theorem object_checked : objectWords = mfmaWords 512 := by decide +kernel

abbrev Matrix8 := Nat → Nat → BitVec 8

def pack (a b : Matrix8) (addr : Nat) :=
  let j := addr % 512
  let axis := j / 8 % 16
  let k := j / 128 * 8 + j % 8
  if addr < 512 then a axis k else b k axis

def dot (term : Fin 32 → BitVec 32) := ((List.finRange 32).map term).sum

def mul8 (a b : BitVec 8) : BitVec 32 := a.signExtend 32 * b.signExtend 32

/-- ISA reading for one result slot. The k-group selects a source lane;
low three bits select a signed byte of that lane's little-endian register pair. -/
def slot (mem : Nat → BitVec 8) (baseB lane reg : Nat) := dot fun k =>
  let group := 16*(k.val/8)
  mul8 (mem (8*(group + 4*(lane/16)+reg) + k.val%8))
       (mem (baseB + (8*(group + lane%16) + k.val%8)))

/-- Decode a stored word by its linear address, not by its mathematical row. -/
def output (code : List Nat) (mem : Nat → BitVec 8) (initial : Nat → BitVec 32) (j : Nat) :=
  if code = mfmaWords (bOffset code) then some (if j < 256 then slot mem (bOffset code) (j/4) (j%4) else initial j) else none

-- Prove the inverse fragment mapping independent of matrix contents.
private theorem coordinates : ∀ (r c : Fin 16) (k : Fin 32),
    let lane := r.val/4*16+c.val
    let j := 4*lane+r.val%4
    let a := 8*(16*(k.val/8)+4*((j/4)/16)+j%4)+k.val%8
    let b := 8*(16*(k.val/8)+(j/4)%16)+k.val%8
    j < 256 ∧ a < 512 ∧ b < 512 ∧ a%512/8%16 = r.val ∧ b%512/8%16 = c.val ∧
      a%512/128*8+(a%512)%8 = k.val ∧ b%512/128*8+(b%512)%8 = k.val := by decide +kernel

theorem object_result (a b : Matrix8) (initial : Nat → BitVec 32) (r c : Fin 16) :
    output objectWords (pack a b) initial (4*(r.val/4*16+c.val)+r.val%4) =
      some (dot (fun k => mul8 (a r.val k.val) (b k.val c.val))) := by
  have offset : bOffset (mfmaWords 512) = 512 := rfl
  simp only [output, object_checked, offset, if_true, if_pos (coordinates r c 0).1, Option.some.injEq, slot]
  apply congrArg dot; funext k
  obtain ⟨_, ha, hb, ra, cb, ka, kb⟩ := coordinates r c k
  simp only [pack, if_pos ha, Nat.not_lt.mpr (Nat.le_add_right 512 _), if_false,
    Nat.add_mod_left, ra, cb, ka, kb]

private theorem accumulate (a b : Fin 32 → BitVec 8) (ks : List (Fin 32)) :
    let terms := ks.map (fun k => (a k).toInt * (b k).toInt)
    (ks.map (fun k => mul8 (a k) (b k))).sum = BitVec.ofInt 32 terms.sum ∧
    terms.sum.natAbs ≤ ks.length * 16384 := by
  have finite : ∀ x : Fin 256, (BitVec.ofFin x : BitVec 8).toInt.natAbs ≤ 128 := by decide +kernel
  have byte (x : BitVec 8) : x.toInt.natAbs ≤ 128 := finite x.toFin
  induction ks with
  | nil => exact ⟨rfl, Nat.le_refl 0⟩
  | cons k ks ih =>
    obtain ⟨eq, bound⟩ := ih
    constructor
    · simp only [List.map_cons, List.sum_cons, mul8, BitVec.signExtend, BitVec.ofInt_add,
        BitVec.ofInt_mul] at eq ⊢
      rw [eq]
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul]; have := Nat.mul_le_mul (byte (a k)) (byte (b k)); omega

theorem exact_integer (a b : Matrix8) (initial : Nat → BitVec 32) (r c : Fin 16) :
    let z := ((List.finRange 32).map (fun k => (a r.val k.val).toInt * (b k.val c.val).toInt)).sum
    output objectWords (pack a b) initial (4*(r.val/4*16+c.val)+r.val%4) = some (BitVec.ofInt 32 z) ∧
    z.natAbs ≤ 524288 := by
  obtain ⟨eq, bound⟩ := accumulate (fun k => a r.val k.val) (fun k => b k.val c.val) (List.finRange 32)
  exact ⟨(object_result a b initial r c).trans (congrArg some eq), bound⟩

theorem frame (mem : Nat → BitVec 8) (initial : Nat → BitVec 32) (hj : 256 ≤ j) :
    output objectWords mem initial j = some (initial j) := by
  have offset : bOffset (mfmaWords 512) = 512 := rfl
  simp [output, object_checked, offset, Nat.not_lt.mpr hj]
