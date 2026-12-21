import Std

/-! Absolute magnitudes in units of 2^-149. Finite f32 inputs only. Keeping the
sign bit separate preserves negative zero. Invalid modes are not guessed. -/
namespace RocmLeanVerify.Rounding

/-- Nearest integer quotient, midpoint to even. -/
def nearest (n u : Nat) :=
  let q := n/u; let twice := 2*(n%u)
  if twice > u ∨ (twice = u ∧ q%2 = 1) then q+1 else q

theorem half_ulp (n u : Nat) (hu : 0 < u) :
    2*n ≤ 2*(nearest n u*u)+u ∧ 2*(nearest n u*u) ≤ 2*n+u := by
  have div := Nat.div_add_mod n u
  have rem := Nat.mod_lt n hu
  simp only [nearest]; split <;> rename_i h <;> constructor <;> simp [Nat.add_mul, Nat.mul_comm (n/u) u] <;> omega

/-- f32 bits, decoded exactly; no host floating arithmetic. -/
def magnitude (bits : BitVec 32) : Option Nat := do
  let e := bits.toNat/2^23%256; let f := bits.toNat%2^23
  guard (e < 255)
  return if e == 0 then f else (2^23+f)*2^(e-1)

/-- Binary16 spacing cannot shrink below 2^-24. -/
def shift (n : Nat) := max 125 (n.log2-10)

def pack (sign n : Nat) :=
  let s := shift n; let k := nearest n (2^s)
  let mag := if k < 1024 then k else 1024*(s-124)+k-1024
  sign*32768 + (if mag < 31744 then mag else 31744) -- overflow to infinity

def encode (bits : BitVec 32) := (magnitude bits).map (pack (bits.toNat/2^31))

def halfMagnitude (bits : Nat) : Option Nat := do
  let e := bits/1024%32; let f := bits%1024
  guard (e < 31)
  return if e = 0 then f*2^125 else (1024+f)*2^(124+e)

/-- Encode/decode preserves the rounded grid point, including carry into the
next binade. k=2048 at the top exponent is overflow, excluded explicitly. -/
theorem grid (s k sign : Nat) (hs : 125 ≤ s ∧ s ≤ 154) (hk : k ≤ 2048)
    (subnormal : k < 1024 → s = 125) (finite : s = 154 → k < 2048) :
    let mag := if k < 1024 then k else 1024*(s-124)+k-1024
    halfMagnitude (sign*32768 + (if mag < 31744 then mag else 31744)) = some (k*2^s) := by
  simp only [halfMagnitude]
  by_cases small : k < 1024
  · have := subnormal small; subst s
    simp [small, show k < 31744 by omega, show (sign*32768+k)/1024%32 = 0 by omega,
      show (sign*32768+k)%1024 = k by omega, guard]
  · simp only [if_neg small]
    have m : 1024*(s-124)+k-1024 < 31744 := by
      by_cases h : s = 154
      · have := finite h; omega
      · omega
    rw [if_pos m]
    by_cases carry : k = 2048
    · subst k
      have he : (sign*32768+(1024*(s-124)+2048-1024))/1024%32 = s-123 := by omega
      have hf : (sign*32768+(1024*(s-124)+2048-1024))%1024 = 0 := by omega
      rw [he,hf]
      simp [show s-123 < 31 by omega, show s-123 ≠ 0 by omega,
        show 124+(s-123) = s+1 by omega, Nat.pow_succ, guard]; omega
    · have he : (sign*32768+(1024*(s-124)+k-1024))/1024%32 = s-124 := by omega
      have hf : (sign*32768+(1024*(s-124)+k-1024))%1024 = k-1024 := by omega
      simp [he,hf, show s-124 < 31 by omega, show s-124 ≠ 0 by omega,
        show 124+(s-124) = s by omega, show 1024+(k-1024) = k by omega, guard]

private theorem binade (bound : n ≤ 2047*2^154) :
    let s := shift n; let k := nearest n (2^s)
    (125 ≤ s ∧ s ≤ 154) ∧ k ≤ 2048 ∧ (k < 1024 → s = 125) ∧ (s = 154 → k < 2048) := by
  let s := shift n
  let u := 2^s
  let k := nearest n u
  have hu : 0 < u := Nat.two_pow_pos _
  have log : n.log2 < 165 := by
    by_cases h : n = 0
    · subst n; decide
    · exact (Nat.log2_lt h).2 (Nat.lt_of_le_of_lt bound (by decide))
  have hs : 125 ≤ s ∧ s ≤ 154 := by dsimp [s,shift]; constructor <;> omega
  have q : n/u < 2048 := by
    apply (Nat.div_lt_iff_lt_mul hu).2
    have h := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=n))
      (Nat.pow_le_pow_right (n:=2) (by decide) (show n.log2+1 ≤ 11+s by dsimp [s,shift]; omega))
    simpa [Nat.pow_add,u] using h
  have hk : n/u ≤ k ∧ k ≤ n/u+1 := by dsimp [k,nearest]; split <;> constructor <;> omega
  have sub (small : k < 1024) : s = 125 := by
    apply Decidable.byContradiction; intro h
    have eq : 10+s = n.log2 := by dsimp [s,shift] at h ⊢; omega
    have nz : n ≠ 0 := by intro z; subst n; exact h rfl
    have le := (Nat.le_log2 nz).1 (Nat.le_of_eq eq)
    rw [Nat.pow_add] at le
    have := (Nat.le_div_iff_mul_le hu).2 (show 1024*u ≤ n from le); omega
  have finite (h : s = 154) : k < 2048 := by
    have ub : u = 2^154 := by rw [show u = 2^s from rfl,h]
    have le : n ≤ 2047*u := ub ▸ bound
    by_cases top : n/u = 2047
    · have dv := Nat.div_add_mod n u
      rw [top,Nat.mul_comm u 2047] at dv
      have rem : n%u = 0 := by omega
      simp [k,nearest,top,rem,Nat.ne_of_lt hu]
    · omega
  exact ⟨hs,by change k ≤ 2048; omega,sub,finite⟩

/-- All finite f32 magnitudes through 65504: decoded binary16 error is at most
half the destination spacing. One unit here is 2^-149. -/
theorem conversion (sign n : Nat) (bound : n ≤ 2047*2^154) :
    ∃ stored, halfMagnitude (pack sign n) = some stored ∧
      2*n ≤ 2*stored+2^(shift n) ∧ 2*stored ≤ 2*n+2^(shift n) := by
  have h := binade bound
  let s := shift n; let k := nearest n (2^s)
  refine ⟨k*2^s, ?_, half_ulp n (2^s) (Nat.two_pow_pos _)⟩
  exact grid s k sign h.1 h.2.1 h.2.2.1 h.2.2.2

theorem pack_sign (sign n : Nat) : pack sign n / 32768 = sign := by simp only [pack]; split <;> split <;> omega

/-- gfx950 VOP1 VGPR-source conversion in the audited RN/preserve-denorm mode.
The caller supplies the decoded source register's value, not the expected result. -/
def cvt (rsrc1 word : Nat) (v : Nat → BitVec 32) : Option Nat := do
  guard (rsrc1/4096%256 = 0xf0 ∧ word &&& 0xfe01ff00 = 0x7e001500)
  encode (v (word%256))

theorem cvt_bound (mode : rsrc1/4096%256 = 0xf0) (op : word &&& 0xfe01ff00 = 0x7e001500)
    (hn : magnitude (v (word%256)) = some n) (domain : n ≤ 2047*2^154) :
    ∃ b, cvt rsrc1 word v = some b ∧ ∃ stored, halfMagnitude b = some stored ∧
      2*n ≤ 2*stored+2^(shift n) ∧ 2*stored ≤ 2*n+2^(shift n) := by
  let sign := (v (word%256)).toNat/2^31
  refine ⟨pack sign n, ?_, conversion sign n domain⟩
  simp [cvt,mode,op,guard,encode,hn,sign]

/-- Exact half -> single. NaN payload/exception handling is not guessed. -/
def widen (half : Nat) (preserveInput : Bool) : Option Nat := do
  let e := half/1024%32; let f := half%1024; let sign := (half/32768%2)*2^31
  if e==31 then guard (f==0); return sign+0x7f800000
  if e != 0 then return sign+(e+112)*2^23+f*8192
  if f==0 || !preserveInput then return sign
  let k := f.log2
  return sign+(k+103)*2^23+(f-2^k)*2^(23-k)

/-- Packed RN conversion forces nearest-even. Optional half-output flush, no
FP16 overflow clamp. All finite f32 subnormals round to half zero. -/
def narrow (word : Nat) (preserveOutput : Bool) : Option Nat := do
  let bits := BitVec.ofNat 32 word; let sign := bits.toNat/2^31
  if bits.toNat/2^23%256==255 then guard (bits.toNat%2^23==0); return sign*32768+0x7c00
  let half ← encode bits
  return if !preserveOutput && half%32768<1024 then sign*32768 else half

/-- BF16 shares the f32 exponent. For finite normals, round off the low
16 significand bits, carrying into the exponent when necessary. Subnormal
inputs and NaN payloads are deliberately outside this mode-independent rule. -/
def narrowBF (word : Nat) : Option Nat := do
  let mag := word%2^31; let e := mag/2^23
  guard (word<2^32 && (mag==0 || (0<e && e<255) || mag==0x7f800000))
  return word/2^31*32768 + nearest mag 65536

inductive HalfOp where | widen (dst src : Nat) (high : Bool) | pack (dst a b : Nat) (bf : Bool)

def halfOp : List Nat → Option HalfOp
  | [w] => if w &&& 0xfe01ff00 == 0x7e001700 then some (.widen (w/2^17%256) (w%256) false) else none
  | [w,arg] => do
    if w &&& 0xfe01ffff == 0x7e0016f9 then
      guard (arg/256==0x506); return .widen (w/2^17%256) (arg%256) true
    guard ((w/256==0xd26700 || w/256==0xd26800) && arg<2^18 && arg%512≥256 && arg/512≥256)
    return .pack (w%256) (arg%256) (arg/512%256) (w/256==0xd26800)
  | _ => none

end RocmLeanVerify.Rounding
