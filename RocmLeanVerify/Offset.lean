import RocmLeanVerify.VMWindow

/-! One uniform bias plus an immutable, bounded lane-dependent offset. A
successful normalization holds for *every* value of the offset, not just
sample lanes. This is the form left by address setup in the GEMM loop. -/
namespace RocmLeanVerify.Offset

inductive Form where | const (x : Nat) | lane (bias tag bits : Nat)
  deriving DecidableEq, Repr

def Form.eval (f : Fin 64 → Nat → Nat) (l : Fin 64) : Form → Nat
  | .const x => x | .lane b t n => b+(f l t)%2^n

def Form.addConst (c : Nat) : Form → Form
  | .const x => .const (c+x) | .lane b t n => .lane (c+b) t n

theorem eval_addConst (x : Form) : (x.addConst c).eval f l = c+x.eval f l := by
  cases x <;> simp [Form.eval,Form.addConst,Nat.add_assoc]

def Form.orConst (c : Nat) : Form → Option Form
  | .const x => some (.const (c ||| x))
  | .lane b t n => do
    guard (c%2^n==0 && b%2^n==0)
    return .lane (c ||| b) t n

theorem eval_orConst (x : Form) (h : x.orConst c = some y) : y.eval f l = c ||| x.eval f l := by
  cases x with
  | const a => simp [Form.orConst] at h; cases h; rfl
  | lane b t n =>
    simp [Form.orConst, guard] at h
    split at h
    · rename_i ok; cases h; simp only [Form.eval]
      have low := Nat.mod_lt (f l t) (Nat.two_pow_pos n)
      have cb := ok.1; have bb := ok.2
      have ab := VMWindow.aligned_or b n _ low bb
      have both : (c ||| b)%2^n=0 := by rw [Nat.or_mod_two_pow,cb,bb]; rfl
      rw [← VMWindow.aligned_or _ _ _ low both,← ab,Nat.or_assoc]
    · cases h

def Form.upper : Form → Nat | .const x => x | .lane b _ n => b+2^n-1

theorem eval_le (x : Form) : x.eval f l ≤ x.upper := by
  cases x with
  | const _ => exact Nat.le_refl _
  | lane b t n => simp only [Form.eval,Form.upper]; have := Nat.mod_lt (f l t) (Nat.two_pow_pos n); omega

private def candidate (op : VMWindow.Binary) (x y : Form) : Option Form :=
  match op,x,y with
    | .add,.const c,v | .add,v,.const c => some (v.addConst c)
    | .bor,.const c,v | .bor,v,.const c => v.orConst c
    | .xor,.const a,.const b => some (.const (a ^^^ b))
    | .shl,.const a,.const b => some (.const (a <<< (b%32)))
    | _,_,_ => none

def binary (op : VMWindow.Binary) (x y : Form) : Option Form := do
  let z ← candidate op x y
  if z.upper<2^32 then some z else none

def value (op : VMWindow.Binary) (a b : Nat) := match op with
  | .add => a+b | .bor => a ||| b | .xor => a ^^^ b | .shl => a <<< (b%32)

theorem binary_sound (h : binary op x y = some z) :
    z.eval f l = value op (x.eval f l) (y.eval f l) % 2^32 := by
  cases e : candidate op x y with
  | none => simp [binary,e] at h
  | some v =>
    simp [binary,e] at h
    obtain ⟨bound,rfl⟩ := h
    suffices eq : v.eval f l = value op (x.eval f l) (y.eval f l) by
      rw [← eq,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (eval_le _) bound)]
    cases op <;> cases x <;> cases y <;> simp only [candidate,Option.some.injEq] at e <;>
      first | contradiction | (subst v; simp [value,Form.eval,Form.addConst,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]) |
        exact eval_orConst _ e | exact (eval_orConst _ e).trans (Nat.or_comm ..)

abbrev Regs := Nat → Option Form

inductive Packet where
  | put (width m0 resource soff : Nat) (voff : Form) (descriptor : List Nat)
  | get (width dst : Nat) (addr : Form)
  | mat (op : VMWindow.MatrixOp) | waitVM (limit : Nat) | waitDS | meet | latch (backDwords : Nat)
  deriving DecidableEq, Repr

-- Main/exit projection only. Source SRD words are captured separately at
-- each put; no reset of the register file at phase boundaries.
def replay (r : Regs) : List (List Nat) → Option (List Packet × Regs)
  | [] => some ([],r)
  | row :: rows => do
    let w :: ws := row | none
    let emit := fun e rf => (replay rf rows).map fun (es,out) => (e::es,out)
    if row==[0xbf8cc07f] then return ← emit .waitDS r
    if row==[0xbf8a0000] then return ← emit .meet r
    if w/16==0xbf8c0f7 && ws.isEmpty then return ← emit (.waitVM (w%16)) r
    if w==0xd3ac0000 then return ← emit (.mat (← VMWindow.matrixOp row)) r
    if w/65536==0xbf0b && ws.isEmpty then return ← replay r rows
    if w/65536==0xbf84 then
      guard (rows.isEmpty && ws.isEmpty && w%65536≥32768); return ([.latch (65536-w%65536)],r)
    if w==0xe0511000 || w==0xe05d1000 then
      let [lo] := ws | none
      guard (lo/256%256==0 && lo/2^21%8==0 && lo/2^24<102)
      let .const base ← r 124 | none
      let .const off ← r (lo/2^24) | none
      let d := 4*(lo/65536%32); let width := if w==0xe0511000 then 4 else 16
      let desc ← (List.range 4).mapM fun j => do
        let .const n ← r (d+j) | none
        pure n
      return ← emit (.put width base d off (← r (256+lo%256)) desc) r
    if w/65536==0xd86c || w/65536==0xd9fe then
      let [lo] := ws | none
      let d := lo/2^24; let width := if w/65536==0xd86c then 4 else 16
      guard (lo/256%65536==0 && d+width/4≤256)
      let addr := (← r (256+lo%256)).addConst (w%65536)
      return ← emit (.get width d addr) (fun i => if 256+d≤i && i<256+d+width/4 then none else r i)
    replay (← VMWindow.aluWith Form.const binary w ws r) rows

end RocmLeanVerify.Offset
