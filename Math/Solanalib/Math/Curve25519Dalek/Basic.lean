import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Solanalib.Math.Curve25519Dalek.PrimeCerts
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Dalek field mathematics

The field constants, Montgomery cancellation and finite-field lemmas are reused
from the existing Dalek mathematics.
The direct implementation has a proved representation bridge.
See `Math/README.md` for the development and attribution records.
-/

namespace Solanalib.Math.Curve25519Dalek

/-! ## Constants -/

/-- Curve25519 is the elliptic curve over the prime field with order p -/
def p : Nat := 2^255 - 19

/-- The group order L for Scalar52 arithmetic -/
def L : Nat := 2^252 + 27742317777372353535851937790883648493

/-- The Montgomery constant R = 2^260 used for Scalar52 Montgomery form conversions -/
def R : Nat := 2^260

/-- The cofactor of Curve25519 -/
def h : Nat := 8

/-- The constant d in the defining equation for the twisted Edwards curve:
    ax^2 + y^2 = 1 + dx^2y^2 -/
def d : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- The constant a in the defining equation for the twisted Edwards curve:
    ax^2 + y^2 = 1 + dx^2y^2 -/
def a : Int := -1

/-! ## Scalar Montgomery arithmetic helpers -/

set_option exponentiation.threshold 260 in
/-- Cancel `R` from both sides of a congruence mod `L`.
    Used in Montgomery-form scalar specs (Scalar.reduce, Scalar52.mul). -/
lemma cancelR {a b : ℕ} (h : a * R ≡ b * R [MOD L]) : a ≡ b [MOD L] := by
  have hcoprime : Nat.Coprime R L := by
    unfold R L
    exact Nat.Coprime.pow_left 260 (by norm_num [Nat.Coprime])
  exact Nat.ModEq.cancel_right_of_coprime hcoprime.symm h

theorem L_lt : L < 2^260 := by
  unfold L
  omega

/-! ## Primality and CurveField -/

instance : Fact (Nat.Prime p) := ⟨PrimeCert.prime_p⟩
instance : Fact (Nat.Prime L) := ⟨PrimeCert.prime_L⟩

namespace Edwards

/-- The finite field F_p where p = 2^255 - 19. -/
abbrev CurveField : Type := ZMod p

/-- Helper lemma for modular arithmetic lifting -/
theorem lift_mod_eq (a b : ℕ) (h : a % p = b % p) : (a : CurveField) = (b : CurveField) :=
  (ZMod.natCast_eq_natCast_iff a b p).mpr h

end Edwards

/-! ## Field Utility Functions -/

namespace curve25519_dalek.math

open Edwards ZMod

/-- Nat.ModEq against zero as a remainder equality. -/
theorem modEq_zero_iff (a n : ℕ) : a ≡ 0 [MOD n] ↔ a % n = 0 := by
  simp [Nat.ModEq]

/-- Nat.ModEq against one modulo the field prime `p`. -/
theorem modEq_one_iff (a : ℕ) : a ≡ 1 [MOD p] ↔ a % p = 1 := by
  simp only [Nat.ModEq]
  have : 1 % p = 1 := by
    unfold p
    decide
  rw [this]

/-- Squaring preserves equality modulo `p` after moving one term across zero. -/
theorem nat_sq_of_add_modeq_zero {a b p : ℕ}
    (h : a + b ≡ 0 [MOD p]) :
    a^2 ≡ b^2 [MOD p] := by
  have h1 := h.mul_left a
  have h2 := h.mul_right b
  simp only [zero_mul] at h2
  have h1' : a * a + a * b ≡ 0 [MOD p] := by
    simpa only [Nat.mul_add, mul_zero] using h1
  have h2' : a * b + b * b ≡ 0 [MOD p] := by
    simpa only [Nat.add_mul] using h2
  have hsum : a * b + a * a ≡ a * b + b * b [MOD p] := by
    rw [add_comm]
    apply Nat.ModEq.symm at h2'
    exact Nat.ModEq.trans h1' h2'
  apply Nat.ModEq.add_left_cancel' at hsum
  simpa only [pow_two] using hsum

/-- Squaring after reduction modulo `p` agrees with squaring first modulo `p`. -/
theorem mod_sq_mod (a p : ℕ) : (a % p)^2 ≡ a^2 [MOD p] := by
  exact (Nat.mod_modEq a p).pow 2

/-- Multiplication after reduction modulo `p` agrees with multiplication first modulo `p`. -/
theorem mod_mul_mod (a b : ℕ) : (a % p) * (b % p) ≡ a * b [MOD p] := by
  exact ((Nat.mod_modEq a p).mul_right (b % p)).trans ((Nat.mod_modEq b p).mul_left a)

/-- Square-then-multiply form of `mod_sq_mod`. -/
theorem mod_sq_mod_mul (a b p : ℕ) : (a % p)^2 * b ≡ a^2 * b [MOD p] := by
  exact (Nat.ModEq.mul_right b (mod_sq_mod a p))

/-- Equality form of `mod_sq_mod_mul`. -/
theorem mod_sq_mod_mul_eq (a b p : ℕ) : ((a % p)^2 * b) % p = (a^2 * b) % p := by
  rw [← Nat.ModEq]
  exact mod_sq_mod_mul a b p

/-- Equality form of `mod_sq_mod`. -/
theorem mod_sq_mod_eq (a p : ℕ) : ((a % p)^2) % p = (a^2) % p := by
  exact (Nat.mod_modEq a p).pow 2

/-- Alias for `mod_sq_mod_eq`. -/
theorem sq_mod_eq_mod_sq (a p : ℕ) : ((a % p)^2) % p = (a^2) % p :=
  mod_sq_mod_eq a p

/-- Zero divisors do not exist modulo a prime. -/
theorem mul_zero_eq_or {a b p : ℕ} {hp : p.Prime}
    (hab : a * b ≡ 0 [MOD p]) :
    a ≡ 0 [MOD p] ∨ b ≡ 0 [MOD p] := by
  rw [Nat.ModEq] at hab
  have h_dvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero hab
  obtain ha | hb := hp.dvd_mul.mp h_dvd
  · left
    exact Nat.mod_eq_zero_of_dvd ha
  · right
    exact Nat.mod_eq_zero_of_dvd hb

/-- SQRT_M1: The square root of -1 in the field (used for Elligator inverse sqrt).
    Value: 19681161...84752 -/
def sqrt_m1 : ZMod p :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

lemma p_sub_one_cast : (↑(p - 1) : ZMod p) = -1 := by
  rw [Nat.cast_sub (by decide : 1 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_one]

lemma ringChar_ne_two : ringChar (ZMod p) ≠ 2 := by
  suffices p ≠ 2 by simpa [ZMod.ringChar_zmod_n p]
  norm_num [p]

lemma ne_zero_of_not_isSquare {a : ZMod p} (h : ¬ IsSquare a) : a ≠ 0 := by by_contra; simp_all

/-- In a finite field of odd characteristic, the product of two non-squares is a square. -/
theorem FiniteField.isSquare_mul_of_not_isSquare {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a b : F} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  have := Fintype.ofFinite F
  have ha0 : a ≠ 0 := by intro h; exact ha (h ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := by intro h; exact hb (h ▸ IsSquare.zero)
  have half_pow_neg {z : F} (hz : z ≠ 0) (hns : ¬ IsSquare z) :
      z^(Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar hz).resolve_left
      (fun h1 => hns ((FiniteField.isSquare_iff hchar hz).mpr h1))
  rw [FiniteField.isSquare_iff hchar (mul_ne_zero ha0 hb0),
      mul_pow, half_pow_neg ha0 ha, half_pow_neg hb0 hb]
  norm_num

private lemma sqrt_m1_sq_nat :
    19681161376707505956807079304988542015446066515923890162744021073123829784752^2 % p =
    p - 1 := by
  decide

/-- `sqrt_m1` really is a square root of `-1` in `ZMod p`. -/
lemma sqrt_m1_sq : (sqrt_m1 : ZMod p)^2 = -1 := by
  unfold sqrt_m1
  have h : (((19681161376707505956807079304988542015446066515923890162744021073123829784752
^2 : ℕ)) : ZMod p) =
      ((p - 1 : ℕ) : ZMod p) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (by simpa [Nat.ModEq] using sqrt_m1_sq_nat)
  push_cast at h
  rwa [p_sub_one_cast] at h

/-- `sqrt_m1` is not itself a square; otherwise there would be an element of order `8` in `F_pˣ`. -/
lemma sqrt_m1_not_square : ¬ IsSquare sqrt_m1 := by
  rintro ⟨y, hy⟩
  rw [← pow_two] at hy
  have y4 : y^4 = -1 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, ← hy, sqrt_m1_sq]
  have hy_ne_zero : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow (by norm_num)] at y4
    norm_num at y4
  have y8 : y^8 = 1 := by
    rw [show 8 = 4 * 2 by norm_num, pow_mul, y4]
    norm_num
  have h_order : orderOf y = 8 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) y8 ?_
    intro q hprime hdvd
    have hq : q = 2 := by
      rw [show 8 = 2^3 by norm_num] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hdvd)
    rw [hq, show 8 / 2 = 4 by norm_num, y4]
    intro h_eq
    have h_two : (2 : ZMod p) = 0 := by
      have := congrArg (fun z : ZMod p => z + 1) h_eq
      have h_zero : (0 : ZMod p) = 2 := by linear_combination this
      exact h_zero.symm
    have h_dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h_two
    norm_num [p] at h_dvd
  have order_div : 8 ∣ (p - 1) := by
    simpa [ZMod.card, h_order] using ZMod.orderOf_dvd_card_sub_one hy_ne_zero
  have not_dvd : ¬ 8 ∣ (p - 1) := by
    intro h8
    have mod_zero : (p - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    norm_num [p] at mod_zero
  exact not_dvd order_div

/-! ## Isogeny Constants
    We use `@[irreducible]` to prevent the simplifier from unfolding
    these massive literals, which crashes the server.
-/

/-- Raw value for sqrt(ad - 1). Kept private so it's not accidentally used. -/
private def sqrt_ad_minus_one_val : Nat :=
  25063068953384623474111414158702152701244531502492656460079210482610430750235

/-- Square root of (a * d - 1). Used in the Ristretto isogeny map
(Step 7 of elligator_ristretto_flavor).
Since a = -1, this is sqrt(-d - 1). -/
def sqrt_ad_minus_one : ZMod p := sqrt_ad_minus_one_val

/-- Unfold `sqrt_ad_minus_one` to the raw Nat cast. Proved before `@[irreducible]` takes effect. -/
lemma sqrt_ad_minus_one_eq_val : sqrt_ad_minus_one = (sqrt_ad_minus_one_val : ZMod p) := rfl

/-- Key Property: `sqrt_ad_minus_one` is actually the square root of `-d - 1`. -/
lemma sqrt_ad_minus_one_sq : sqrt_ad_minus_one^2 = -d - 1 := by decide

attribute [irreducible] sqrt_ad_minus_one

/-- Helper: The constant is non-zero. -/
lemma sqrt_ad_minus_one_ne_zero : sqrt_ad_minus_one ≠ 0 := by
  intro h
  have h_sq : sqrt_ad_minus_one^2 = 0 := by rw [h]; ring
  rw [sqrt_ad_minus_one_sq] at h_sq
  dsimp only [d] at h_sq
  norm_num at h_sq
  contradiction

/-- Binary exponentiation on `ZMod p`, structurally recursive on a fuel argument.

`Monoid.npow` unfolds unarily, so `x^n` at the exponents used here is not evaluable; this is. -/
def powAux : Nat → ZMod p → Nat → ZMod p
  | 0, _, _ => 1
  | f + 1, x, n =>
    if n = 0 then 1
    else if n % 2 = 1 then x * powAux f (x * x) (n / 2) else powAux f (x * x) (n / 2)

theorem powAux_eq : ∀ (f n : Nat) (x : ZMod p), n < 2^f → powAux f x n = x^n
  | 0, n, x, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [powAux]
  | _ + 1, 0, x, _ => by simp [powAux]
  | f + 1, n + 1, x, hn => by
    have hhalf : (n + 1) / 2 < 2^f := by
      have h2 : (n + 1) / 2 < 2^(f + 1) / 2 :=
        Nat.div_lt_div_of_lt_of_dvd ⟨2^f, by ring⟩ hn
      simpa [pow_succ, Nat.mul_div_cancel] using h2
    have hrec : powAux f (x * x) ((n + 1) / 2) = x^(2 * ((n + 1) / 2)) := by
      rw [powAux_eq f ((n + 1) / 2) (x * x) hhalf, ← sq, ← pow_mul, mul_comm]
    rw [powAux, ite_eq_right (Nat.succ_ne_zero n)]
    by_cases hpar : (n + 1) % 2 = 1
    · have harith : 2 * ((n + 1) / 2) + 1 = n + 1 := by omega
      rw [ite_eq_left hpar, hrec, ← pow_succ', harith]
    · have harith : 2 * ((n + 1) / 2) = n + 1 := by omega
      rw [ite_eq_right hpar, hrec, harith]

-- Sealed once `powAux_eq` is available. The recursive argument squares at each step, so any
-- Tactics such as `split_ifs` and `rw [ite_eq_left _]` put an unfolded `powAux` into `whnf`, which
-- produces a term of size `2^fuel`. Downstream reasoning goes through `powAux_eq`.
attribute [irreducible] powAux

/-- The square-root exponent. `p ≡ 5 (mod 8)`, so `x^((p + 3) / 8)` squares to `x` or to `-x`. -/
def sqrtExp : Nat := (p + 3) / 8

theorem sqrtExp_lt : sqrtExp < 2^256 := by norm_num [sqrtExp, p]

theorem four_mul_sqrtExp : 4 * sqrtExp = p / 2 + 2 := by norm_num [sqrtExp, p]

/-- For a square `x`, `x^((p + 3) / 8)` is a root of `x` or of `-x`. -/
theorem sq_pow_sqrtExp {x : ZMod p} (h : IsSquare x) :
    (x^sqrtExp)^2 = x ∨ (x^sqrtExp)^2 = -x := by
  rcases eq_or_ne x 0 with rfl | hx
  · left
    rw [zero_pow (by norm_num [sqrtExp, p]), zero_pow (by norm_num)]
  · have heuler : x^(p / 2) = 1 := (ZMod.euler_criterion p hx).mp h
    have hfour : ((x^sqrtExp)^2)^2 = x^2 := by
      rw [← pow_mul, ← pow_mul, show sqrtExp * (2 * 2) = 4 * sqrtExp by ring, four_mul_sqrtExp,
        pow_add, heuler, one_mul]
    have hfac : ((x^sqrtExp)^2 - x) * ((x^sqrtExp)^2 + x) = 0 := by
      linear_combination hfour
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inl (by linear_combination h1)
    · exact Or.inr (by linear_combination h1)

/-- Mathematical square root for ZMod p.
Returns a root if one exists, otherwise 0.

Computable: `p ≡ 5 (mod 8)`, so a single exponentiation gives a root of `x` or of `-x`, and
multiplying by `√-1` corrects the second case. The final branch keeps the "otherwise 0" contract
for non-squares. -/
def sqrt (x : ZMod p) : ZMod p :=
  let r := powAux 256 x sqrtExp
  if r * r = x then r
  else if (r * sqrt_m1) * (r * sqrt_m1) = x then r * sqrt_m1
  else 0

/-- Correctness Lemma:
If x is a square, then (math_sqrt x)^2 = x. -/
lemma sqrt_sq {x : ZMod p} (h : IsSquare x) : (sqrt x)^2 = x := by
  have hpow : powAux 256 x sqrtExp = x^sqrtExp := powAux_eq 256 sqrtExp x sqrtExp_lt
  simp only [sqrt, hpow]
  split_ifs with h1 h2
  · rw [pow_two]; exact h1
  · rw [pow_two]; exact h2
  · exfalso
    rcases sq_pow_sqrtExp h with hcase | hcase
    · exact h1 (by rw [← pow_two]; exact hcase)
    · refine h2 ?_
      have hi := sqrt_m1_sq
      linear_combination (x^sqrtExp)^2 * hi - hcase

/-- Helper: "Is Negative" (LSB is 1).
    Used for sign checks in Ristretto encoding. -/
def is_negative (x : ZMod p) : Bool :=
  x.val % 2 == 1

/-- Helper: Absolute value in Ed25519 context (ensures non-negative / even LSB). -/
def abs_edwards (x : ZMod p) : ZMod p :=
  if is_negative x then -x else x

/-- Square property of the absolute value function.
Since `abs_edwards x` is either `x` or `-x`, its square is always `x^2`. -/
lemma abs_edwards_sq (x : ZMod p) : (abs_edwards x)^2 = x^2 := by
  unfold abs_edwards
  split_ifs <;> ring

/-- `abs_edwards` always produces a non-negative (even parity) value. -/
lemma is_negative_abs_edwards (x : ZMod p) : is_negative (abs_edwards x) = false := by
  unfold abs_edwards
  split_ifs with h
  · -- x is negative (odd parity): result is -x
    unfold is_negative at h ⊢
    by_cases hx : x = 0
    · simp [hx] at h
    · have h_neg_val : (-x : ZMod p).val = p - x.val := by
        rw [ZMod.neg_val]; exact ite_eq_right hx
      rw [h_neg_val]
      have hxlt : x.val < p := x.val_lt
      have hxpos : 0 < x.val := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
      have hp_odd : p % 2 = 1 := by decide
      simp only [beq_iff_eq] at h
      rw [beq_eq_false_iff_ne]
      omega
  · -- x is non-negative: result is x, already non-negative
    exact Bool.eq_false_iff.mpr h

/-- `abs_edwards x` has even parity: `(abs_edwards x).val % 2 = 0`. -/
lemma abs_edwards_val_even' (x : ZMod p) : (abs_edwards x).val % 2 = 0 := by
  have h := is_negative_abs_edwards x
  unfold is_negative at h
  rw [beq_eq_false_iff_ne] at h
  omega

/-- abs_edwards always produces a non-negative (even val) result. -/
lemma abs_edwards_val_even (b : ZMod p) :
    (abs_edwards b).val % 2 = 0 :=
  abs_edwards_val_even' b

/-- If a² = b² and a has even val, then a = abs_edwards b.
    In ZMod p for odd p, the non-negative square root is unique. -/
lemma eq_abs_edwards_of_sq_eq (hp_odd : p % 2 = 1) {a b : ZMod p}
    (h_sq : a^2 = b^2) (ha : a.val % 2 = 0) :
    a = abs_edwards b := by
  have h_sq' : a^2 = (abs_edwards b)^2 := by rw [h_sq, abs_edwards_sq]
  have hab : (abs_edwards b).val % 2 = 0 := abs_edwards_val_even b
  have h_factor : (a - abs_edwards b) * (a + abs_edwards b) = 0 := by
    linear_combination h_sq'
  rcases mul_eq_zero.mp h_factor with h | h
  · exact sub_eq_zero.mp h
  · have heq : a = -(abs_edwards b) := by linear_combination h
    by_cases h0 : abs_edwards b = 0
    · rw [h0, neg_zero] at heq; rw [heq, h0]
    · exfalso
      rw [heq, ZMod.neg_val, ite_eq_right h0] at ha
      have := Nat.add_sub_cancel' (le_of_lt (ZMod.val_lt (abs_edwards b)))
      omega

/-- abs_edwards is invariant under sign: if a² = b² then abs_edwards a = abs_edwards b. -/
lemma abs_edwards_eq_of_sq_eq_sq (hp_odd : p % 2 = 1) {a b : ZMod p}
    (h : a^2 = b^2) : abs_edwards a = abs_edwards b :=
  eq_abs_edwards_of_sq_eq hp_odd (by rw [abs_edwards_sq, h]) (abs_edwards_val_even a)

/-- `abs_edwards` is invariant under negation: `abs_edwards (-x) = abs_edwards x`. -/
lemma abs_edwards_neg (x : ZMod p) : abs_edwards (-x) = abs_edwards x := by
  by_cases hx : x = 0
  · simp [hx]
  · unfold abs_edwards is_negative
    have h_neg_val : (-x : ZMod p).val = p - x.val := by
      rw [ZMod.neg_val]; exact ite_eq_right hx
    rw [h_neg_val]
    have hxlt : x.val < p := x.val_lt
    have hxv : x.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    have hxpos : 0 < x.val := Nat.pos_of_ne_zero hxv
    have hp_odd : p % 2 = 1 := by decide
    have h_par : (p - x.val) % 2 ≠ x.val % 2 := by omega
    by_cases hpx : x.val % 2 = 1
    · have : (p - x.val) % 2 = 0 := by omega
      simp only [beq_iff_eq] at *; simp [hpx, this]
    · have hpx0 : x.val % 2 = 0 := by omega
      have : (p - x.val) % 2 = 1 := by omega
      simp only [beq_iff_eq] at *; simp [hpx0, this]

/-- If `x^2 = y^2` then `abs_edwards x = abs_edwards y`. -/
lemma abs_edwards_eq_of_sq_eq {x y : ZMod p} (h : x^2 = y^2) :
    abs_edwards x = abs_edwards y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h_eq | h_neg
  · rw [h_eq]
  · rw [h_neg, abs_edwards_neg]

/-- Square root with quadratic residue check, matching the Rust `sqrt_ratio_i(x, 1)`.
    Returns (sqrt(x), true) when x is a square, (sqrt(i*x), false) otherwise.
    Note: sqrt_checked 0 = (0, true) since 0 is a square (0² = 0). -/
def sqrt_checked (x : ZMod p) : (ZMod p × Bool) :=
  if sqrt x * sqrt x = x then (abs_edwards (sqrt x), true)
  else (abs_edwards (sqrt (x * sqrt_m1)), false)

/-- Spec: If `sqrt_checked` returns true, the result is a valid square root. -/
theorem sqrt_checked_spec (u : ZMod p) {r : ZMod p} {b : Bool} :
  sqrt_checked u = (r, b) → b = true → r^2 = u := by
  intro h_call h_true
  unfold sqrt_checked at h_call
  split_ifs at h_call with h_sq
  · -- root found: returned (abs_edwards (sqrt u), true)
    obtain ⟨rfl, -⟩ := Prod.mk.inj h_call
    rw [abs_edwards_sq, pow_two]
    exact h_sq
  · -- no root: returned (_, false), contradicts b = true
    obtain ⟨-, hb⟩ := Prod.mk.inj h_call
    exact absurd h_true (by rw [← hb]; decide)

/-- Spec: `sqrt_checked` returns true iff the input is a square. -/
theorem sqrt_checked_iff_isSquare (u : ZMod p) {r : ZMod p} {b : Bool} :
  sqrt_checked u = (r, b) → (b = true ↔ IsSquare u) := by
  intro h_call
  unfold sqrt_checked at h_call
  split_ifs at h_call with h_sq
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h_call
    exact ⟨fun _ => ⟨sqrt u, h_sq.symm⟩, fun _ => rfl⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h_call
    refine ⟨fun h => absurd h (by decide), fun h => absurd ?_ h_sq⟩
    rw [← pow_two]
    exact sqrt_sq h

/-- The first component of `sqrt_checked` is sign-normalised, on both branches.

Info: this proof uses `by_cases`. A `split_ifs` puts the branch condition into `whnf`, which
unfolds `powAux` 256 levels with a squaring argument and blows up the term. -/
theorem is_negative_sqrt_checked (x : ZMod p) : is_negative (sqrt_checked x).1 = false := by
  unfold sqrt_checked
  by_cases h : sqrt x * sqrt x = x
  · rw [ite_eq_left h]; exact is_negative_abs_edwards _
  · rw [ite_eq_right h]; exact is_negative_abs_edwards _

/-- Inverse Square Root, matching the Rust `sqrt_ratio_i(1, u)`. Computes 1/sqrt(u) or 1/sqrt(i * u)
depending on whether u is a square. Guard: inv_sqrt_checked 0 = (0, false) since 1/sqrt(0) is
undefined. This matches Rust `sqrt_ratio_i(1, 0)` returning (Choice(0), 0). -/
def inv_sqrt_checked (u : ZMod p) : (ZMod p × Bool) :=
  if u = 0 then (0, false)
  else (sqrt_checked u).map (·⁻¹) id -- return `sqrt_checked u` but invert the first component.
  -- The alternative using `let` here causes a nightmare later when working with the definition.

/-- For `u ≠ 0`, `inv_sqrt_checked u` equals `(sqrt_checked u)` with first component inverted. -/
private lemma inv_sqrt_checked_unfold (u : ZMod p) (hu : u ≠ 0) :
    inv_sqrt_checked u = (sqrt_checked u).map (·⁻¹) id := by
  delta inv_sqrt_checked; rw [ite_eq_right hu]

/-- Mapping a function over the first component of a pair preserves the second component. -/
private theorem inv_snd_abstract {α β γ : Type*} {f : α → γ} {p : α × β} {q : γ × β}
    (h : q = p.map f id) : q.2 = p.2 := by
  rw [h, Prod.map_snd, id]

/-- If `f` returns a square root when the boolean is `true`, then mapping `(·⁻¹)` over the first
component yields an inverse square root. Proved abstractly to avoid kernel reduction of `ZMod p`. -/
private theorem inv_sqrt_spec_abstract {F : Type*} [Field F] (f : F → F × Bool)
    (f_spec : ∀ {r : F} {b : Bool} (x : F), f x = (r, b) → b = true → r^2 = x)
    {arg I : F} (h : (f arg).map (·⁻¹) id = (I, true)) (hne : arg ≠ 0) : I^2 * arg = 1 := by
  have hI : (f arg).1⁻¹ = I := by simpa only [Prod.map_fst] using congr_arg Prod.fst h
  have hws : (f arg).2 = true := by simpa only [Prod.map_snd, id] using congr_arg Prod.snd h
  have h_sq : (f arg).1^2 = arg := f_spec arg Prod.mk.eta.symm hws
  rw [← hI, inv_pow, h_sq, inv_mul_cancel₀ hne]

/-- If `inv_sqrt_checked arg = (I, true)` and `arg ≠ 0`, then `I` is an inverse square root:
`I^2 * arg = 1`. -/
theorem inv_sqrt_checked_spec' (arg : ZMod p) {I : ZMod p} (h : inv_sqrt_checked arg = (I, true))
    (hne : arg ≠ 0) : I^2 * arg = 1 := by
  rw [inv_sqrt_checked_unfold arg hne] at h
  exact inv_sqrt_spec_abstract sqrt_checked (fun x h hb => sqrt_checked_spec x h hb) h hne

/-- Variant of `inv_sqrt_checked_spec` with `was_square` as a separate hypothesis. -/
theorem inv_sqrt_checked_spec (arg : ZMod p) {I : ZMod p} {was_square : Bool}
    (h : inv_sqrt_checked arg = (I, was_square)) (hws : was_square = true) (hne : arg ≠ 0) :
    I^2 * arg = 1 := by
  subst hws; exact inv_sqrt_checked_spec' arg h hne

/-- `inv_sqrt_checked 0 = (0, false)`. -/
lemma inv_sqrt_checked_zero : inv_sqrt_checked (0 : ZMod p) = ((0 : ZMod p), false) := by
  delta inv_sqrt_checked; rw [ite_eq_left rfl]

/-- For `u ≠ 0`, the boolean component of `inv_sqrt_checked u` equals that of `sqrt_checked u`. -/
lemma inv_sqrt_checked_snd (u : ZMod p) (hu : u ≠ 0) :
    (inv_sqrt_checked u).2 = (sqrt_checked u).2 :=
  inv_snd_abstract (inv_sqrt_checked_unfold u hu)

/-- If `u` is a nonzero square, `(inv_sqrt_checked u).1` is an inverse square root of `u`. -/
theorem inv_sqrt_checked_sq_mul (u : ZMod p) (h : IsSquare u) (hne : u ≠ 0) :
    (inv_sqrt_checked u).1^2 * u = 1 := by
  have h_ws : (inv_sqrt_checked u).2 = true := by
    rw [inv_sqrt_checked_snd u hne]
    exact (sqrt_checked_iff_isSquare u Prod.mk.eta.symm).mpr h
  exact inv_sqrt_checked_spec' u (Prod.ext rfl h_ws) hne

end curve25519_dalek.math

end Solanalib.Math.Curve25519Dalek
