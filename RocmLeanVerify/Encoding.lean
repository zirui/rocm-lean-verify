import Std

/-! Instruction identity only. Table data is translated from a pinned AMD XML;
matching an encoding does not establish legal operands or machine semantics. -/
namespace RocmLeanVerify.Encoding

structure Form where
  name : String
  encoding : String
  condition : String
  words : Nat
  mask : Nat
  bits : Nat
  forbidden : List (Nat × Nat)
  deriving DecidableEq, Repr

def Form.matches (f : Form) (bits available : Nat) :=
  f.words ≤ available && bits &&& f.mask == f.bits && f.forbidden.all (fun (m,v) => bits &&& m != v)

/-- The low dword comes first even for the paired MFMA encoding. -/
def pack (words : List UInt32) := words.foldr (fun w rest => w.toNat ||| (rest <<< 32)) 0

def decode (forms : List Form) (words : List UInt32) : Option Form :=
  let bits := pack (words.take 4)
  match forms.filter (fun f => f.matches bits words.length) with
  | [f] => some f
  | _ => none

theorem decode_iff (forms : List Form) (ws : List UInt32) : decode forms ws = some f ↔
    forms.filter (fun g => g.matches (pack (ws.take 4)) ws.length) = [f] := by
  simp only [decode]; generalize forms.filter (fun g => g.matches (pack (ws.take 4)) ws.length) = xs
  cases xs with
  | nil => simp
  | cons a t => cases t <;> simp [eq_comm]

/-- Unknown or overlapping patterns cannot select one of the candidates by
ordering the table. A successful decode has sufficient actual input words. -/
theorem decode_sound (h : decode forms ws = some f) : f ∈ forms ∧ f.words ≤ ws.length := by
  have mem : f ∈ forms.filter (fun g => g.matches (pack (ws.take 4)) ws.length) := by rw [(decode_iff ..).mp h]; simp
  have := List.mem_filter.mp mem
  exact ⟨this.1,by have hm := this.2; simp [Form.matches] at hm; exact hm.1.1⟩

end RocmLeanVerify.Encoding
