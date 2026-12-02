import Solanalib.Math.Curve25519Dalek.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.LinearCombination

/-!
# Pure Mathematical Foundations for Edwards Curves

This file defines the pure mathematical foundations for Twisted Edwards curves,
independent of any implementation-specific types.

## Contents

1. **Field Definitions**: `CurveField` as `ZMod p` where p = 2^255 - 19
2. **Curve Structure**: Generic `EdwardsCurve` and the specific `Ed25519` instance
3. **Point Structure**: Affine points satisfying the Edwards curve equation
4. **Group Operations**: Addition, negation, scalar multiplication forming an abelian group

## Architecture Note

This file has NO dependencies on `Funs.lean` or `Types.lean`, making it purely mathematical.
Bridge functions that connect to Rust implementation types are in `Edwards/Representation.lean`.

## References

* Bernstein, Birkner, Joye, Lange, Peters: "Twisted Edwards Curves" (2008)
  https://eprint.iacr.org/2008/013.pdf
-/

namespace Solanalib.Math.Curve25519Dalek

namespace Edwards

open ZMod

/-! ## Mathematical Foundations: Twisted Edwards Curves -/

instance : NeZero (2 : CurveField) := ⟨by decide⟩

/-- A Twisted Edwards curve structure defined by parameters a and d. -/
structure EdwardsCurve (F : Type) where
  a : F
  d : F

/-- The specific Ed25519 curve parameters lifted to the field. -/
def Ed25519 : EdwardsCurve CurveField := {
  a := -1,
  d := (d : CurveField)
}

/-- Ed25519 curve parameter d is not a square in the field. -/
lemma d_not_square : ¬IsSquare Ed25519.d := by
  apply (legendreSym.eq_neg_one_iff' p).mp
  norm_num [d, p]

/-- An affine point on the Edwards curve. -/
@[ext]
structure Point {F : Type} [Mul F] [Add F] [Pow F ℕ] [One F] (C : EdwardsCurve F) where
  x : F
  y : F
  on_curve : C.a * x^2 + y^2 = 1 + C.d * x^2 * y^2 := by grind
  deriving Repr

instance : DecidableEq (Point Ed25519) := fun p1 p2 =>
  if hx : p1.x = p2.x then
    if hy : p1.y = p2.y then isTrue (Point.ext hx hy)
    else isFalse (fun h => hy (congrArg Point.y h))
  else isFalse (fun h => hx (congrArg Point.x h))

instance : Inhabited (Point Ed25519) := ⟨{ x := 0, y := 1}⟩

/-- -1 is a square in F_p since p ≡ 1 (mod 4). -/
lemma neg_one_is_square : IsSquare (-1 : CurveField) := by
  apply ZMod.exists_sq_eq_neg_one_iff.mpr; decide

/-! ## Completeness of Twisted Edwards Curves -/

variable {F : Type} [Field F]

section Completeness
variable [NeZero (2 : F)]

/-- Helper to completeness of Twisted Edwards addition:
If λ² = 1 where λ = d·x₁·x₂·y₁·y₂, then d is a square — contradiction. -/
theorem lam_sq_eq_one_impossible
    (C : EdwardsCurve F) (ha : IsSquare C.a) (hd : ¬IsSquare C.d) (p1 p2 : Point C) :
    (C.d * p1.x * p2.x * p1.y * p2.y)^2 ≠ 1 := by
/-
Proof is adapted from https://eprint.iacr.org/2007/286 Theorem 3.3 and
https://eprint.iacr.org/2008/013 Section 6. We write it here for completeness

Recall the twisted curve equation: ax² + y² = 1 + dx²y².
We will show that if a is square, d is nonsquare, and λ := dx₁y₁x₂y₂ ∈ {-1, 1},
we get a contradiction

Lemma 1: dx₁²y₁²(ax₂² + y₂²) = ax₁² + y₁²

  Proof:
    dx₁²y₁²(ax₂² + y₂²)
    = dx₁²y₁² + d²x₁²y₁²x₂²y₂² (curve eq)
    = dx₁²y₁² + λ² (λ def)
    = dx₁²y₁² + 1 (simp)
    = ax₁² + y₁² (by curve eq)

Lemma 2: Let a' = sqrt(a) then
    (a'x₁ + λy₁)² = dx₁²y₁²(a'x₂ + y₂)²

  Proof:
    (a'x₁ + λy₁)²
    = ax₁² + λ²y₁² + 2a'λx₁y₁ (expan)
    = ax₁² + y₁² + 2a'λx₁y₁ (simp)
    = dx₁²y₁²(ax₂² + y₂²) + 2a'λx₁y₁ (lemma 1)
    = dx₁²y₁²(ax₂² + y₂²) (λ def)
      + 2a'dx₁y₁x₂y₂x₁y₁
    = dx₁²y₁²(a'x₂ + y₂)² (simp)

Lemma 3: Let a' = sqrt(a) then
    (a'x₁ - λy₁)² = dx₁²y₁²(a'x₂ - y₂)²
  Proof:
    Proof is identical to Lemma 2

To finish up, consider three cases:
  1. Suppose a'x₂ + y₂ ≠ 0. Since x₁,y₁ ≠ 0 by hypo, we can
     manipulate lemma 2 to get
       d = ((x₁ + λy₁)/x₁y₁(a'x₂ + y₂))²
     and therefore d is a square. Contradiction.
  2. Suppose a'x₂ - y₂ ≠ 0. We can similarly manipulate
     lemma 3 to get
       d = ((x₁ - λy₁)/x₁y₁(a'x₂ - y₂))²
     and therefore d is a square. Contradiction.
  3. Suppose a'x₂ + y₂ = a'x₂ - y₂ = 0. Since a' ≠ 0, we get
     that x₂ = 0. Contradiction.
-/
  by_contra hLamSq
  set lamVal := C.d * p1.x * p2.x * p1.y * p2.y with hlam
  have lem1 :
      C.d * p1.x^2 * p1.y^2 * (C.a * p2.x^2 + p2.y^2) =
        C.a * p1.x^2 + p1.y^2 := by
    linear_combination
      C.d * p1.x^2 * p1.y^2 * p2.on_curve + hLamSq - p1.on_curve
  obtain ⟨a', ha'⟩ := ha
  have lem2 :
      (a' * p1.x + lamVal * p1.y)^2 =
        C.d * p1.x^2 * p1.y^2 * (a' * p2.x + p2.y)^2 := by
    linear_combination
      (C.d * p1.x^2 * p1.y^2 * p2.x^2 - p1.x^2) * ha' +
      p1.y^2 * hLamSq - lem1
  /- From lem2, if any denominator is nonzero, d is a square — contradiction. -/
  have hp2x : p2.x ≠ 0 := by grind
  by_cases hcasePos : a' * p2.x + p2.y = 0
  · by_cases hcaseNeg : a' * p2.x - p2.y = 0
    · /- Both zero ⟹ 2a'x₂ = 0 ⟹ x₂ = 0 (since a' ≠ 0). Contradiction. -/
      exact hp2x <| (mul_eq_zero.mp (show 2 * a' * p2.x = 0 by
        linear_combination (hcasePos + hcaseNeg))).resolve_left
        (mul_ne_zero two_ne_zero (by grind))
    · /- a'x₂ - y₂ ≠ 0 ⟹ d = ((a'x₁ - λy₁) / (x₁y₁(a'x₂ - y₂)))² -/
      exact hd ⟨(a' * p1.x - lamVal * p1.y) /
        (p1.x * p1.y * (a' * p2.x - p2.y)), by
        rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ (by grind))]
        linear_combination -lem2⟩
  · /- a'x₂ + y₂ ≠ 0 ⟹ d = ((a'x₁ + λy₁) / (x₁y₁(a'x₂ + y₂)))² -/
    exact hd ⟨(a' * p1.x + lamVal * p1.y) /
      (p1.x * p1.y * (a' * p2.x + p2.y)), by
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ (by grind))]
      linear_combination -lem2⟩

/-- **Completeness of Twisted Edwards Addition**

For a twisted Edwards curve E_{a,d} over a field k with char(k) ≠ 2,
if a is a square and d is not a square in k, then
for all points (x₁, y₁), (x₂, y₂) on E_{a,d}: 1 + d·x₁x₂y₁y₂ ≠ 0 and 1 - d·x₁x₂y₁y₂ ≠ 0.
This makes the addition law "complete" (no exceptional cases).
-/
theorem complete_addition_denominators_ne_zero
    (C : EdwardsCurve F) (ha : IsSquare C.a) (hd : ¬IsSquare C.d) (p1 p2 : Point C) :
    let lamVal := C.d * p1.x * p2.x * p1.y * p2.y
    (1 + lamVal ≠ 0) ∧ (1 - lamVal ≠ 0) := by
  grind [lam_sq_eq_one_impossible C ha hd p1 p2]

/-- For Ed25519, the addition formula denominators are never zero.
    This follows from the completeness theorem since a = -1 is a square (p ≡ 1 mod 4)
    and d is not a square in F_p. -/
theorem Ed25519.denomsNeZero (p1 p2 : Point Ed25519) :
    let lamVal := Ed25519.d * p1.x * p2.x * p1.y * p2.y
    (1 + lamVal ≠ 0) ∧ (1 - lamVal ≠ 0) :=
  complete_addition_denominators_ne_zero Ed25519 neg_one_is_square d_not_square p1 p2

/-! ## Addition Formulas -/

/-- Implements the unified addition formulas for Twisted Edwards curves. -/
def add_coords (C : EdwardsCurve F) (p1 p2 : F × F) : F × F :=
  let (x₁, y₁) := p1
  let (x₂, y₂) := p2
  let lambda_val := C.d * x₁ * x₂ * y₁ * y₂
  ( (x₁ * y₂ + y₁ * x₂) / (1 + lambda_val), (y₁ * y₂ - C.a * x₁ * x₂) / (1 - lambda_val) )

omit [NeZero (2 : F)] in
/-- **Closure of Twisted Edwards Addition**
The sum of two points on a twisted Edwards curve stays on the curve, provided the denominators in
the addition formula are non-zero. -/
theorem add_closure (C : EdwardsCurve F) (p1 p2 : Point C)
    (h : let lamVal := C.d * p1.x * p2.x * p1.y * p2.y; (1 + lamVal ≠ 0) ∧ (1 - lamVal ≠ 0)) :
    let (x, y) := add_coords C (p1.x, p1.y) (p2.x, p2.y)
    C.a * x^2 + y^2 = 1 + C.d * x^2 * y^2 := by
  set x₁ := p1.x; set y₁ := p1.y
  set x₂ := p2.x; set y₂ := p2.y
  suffices C.a * (x₁ * y₂ + y₁ * x₂)^2 * (1 - x₁ * y₂ * y₁ * x₂ * C.d)^2 +
      (1 + x₁ * y₂ * y₁ * x₂ * C.d)^2 * (y₂ * y₁ - C.a * x₁ * x₂)^2 =
      (1 + x₁ * y₂ * y₁ * x₂ * C.d)^2 * (1 - x₁ * y₂ * y₁ * x₂ * C.d)^2 +
      (x₁ * y₂ + y₁ * x₂)^2 * C.d * (y₂ * y₁ - C.a * x₁ * x₂)^2 by
    have : 1 + x₁ * y₂ * y₁ * x₂ * C.d ≠ 0 := by grind
    have : 1 - x₁ * y₂ * y₁ * x₂ * C.d ≠ 0 := by grind
    unfold add_coords
    field_simp
    assumption
  rw [← sub_eq_zero]
  /- We define polynomials A, B, P, Q such that the LHS of the goal can be written as a linear
  combination of the form P*A + Q*B. A and B are chosen such that p1 and p2 lying on the curve
  implies that A = B = 0 and thus LHS = 0. -/
  let A := C.a * x₁^2 + y₁^2 - (1 + C.d * x₁^2 * y₁^2)
  let B := C.a * x₂^2 + y₂^2 - (1 + C.d * x₂^2 * y₂^2)
  have hA : A = 0 := by linear_combination p1.on_curve
  have hB : B = 0 := by linear_combination p2.on_curve
  let P := (C.a * x₂^2 + y₂^2) + (-C.d * x₂^2 * y₂^2) + (-C.d * x₂^2 * y₁^2 * y₂^2) +
    (-C.a * x₁^2 * x₂^2 * y₂^2 * C.d) + (x₁^2 * y₁^2 * x₂^2 * y₂^4 * C.d^2) +
    (-x₁^2 * y₁^2 * x₂^2 * y₂^2 * C.d^2) + (C.a * x₁^2 * x₂^4 * y₁^2 * y₂^2 * C.d^2)
  let Q := 1 + (-x₁^2 * y₁^2 * y₂^2 * C.d) + (-C.a * x₁^2 * x₂^2 * y₁^2 * C.d) +
    (x₁^4 * x₂^2 * y₁^4 * y₂^2 * C.d^3)
  calc _ = P * A + Q * B := by grind
    _ = P * 0 + Q * 0 := by rw [hA, hB]
    _ = 0 := by ring

end Completeness

/-- The sum of two points on Ed25519 stays on the curve.
    For Ed25519, d is not a square, so the denominators are never zero (complete curve). -/
theorem add_closure_Ed25519 (p1 p2 : Point Ed25519) :
    let (x, y) := add_coords Ed25519 (p1.x, p1.y) (p2.x, p2.y)
    Ed25519.a * x^2 + y^2 = 1 + Ed25519.d * x^2 * y^2 :=
  add_closure Ed25519 p1 p2 (Ed25519.denomsNeZero p1 p2)

/-! ## Group Structure for Ed25519 -/

instance : Add (Point Ed25519) where
  add p1 p2 :=
  let coords := add_coords Ed25519 (p1.x, p1.y) (p2.x, p2.y)
  { x := coords.1
    y := coords.2
    on_curve := add_closure_Ed25519 p1 p2 }

instance : Zero (Point Ed25519) where
  zero := { x := 0, y := 1 }

@[simp] theorem zero_x : (0 : Point Ed25519).x = 0 := rfl
@[simp] theorem zero_y : (0 : Point Ed25519).y = 1 := rfl

instance : Neg (Point Ed25519) where
  neg p := {
    x := -p.x
    y := p.y
    on_curve := by simpa [neg_pow_two] using p.on_curve
  }

@[simp] theorem neg_x (p : Point Ed25519) : (-p).x = -p.x := rfl
@[simp] theorem neg_y (p : Point Ed25519) : (-p).y = p.y := rfl

instance : Sub (Point Ed25519) where
  sub p1 p2 := p1 + (-p2)

def nsmul_Ed25519 (n : ℕ) (p : Point Ed25519) : Point Ed25519 :=
  match n with
  | 0 => 0
  | n + 1 => p + (nsmul_Ed25519 n p)

/-- Binary scalar multiplication, O(log n) point operations.
    Equivalent to `nsmul_Ed25519` but computationally feasible for large scalars like L ~ 2^252. -/
def binary_nsmul_Ed25519 (n : ℕ) (p : Point Ed25519) : Point Ed25519 :=
  if n = 0 then 0
  else
    let half := binary_nsmul_Ed25519 (n / 2) p
    let doubled := half + half
    if n % 2 = 1 then doubled + p else doubled
decreasing_by omega

def zsmul_Ed25519 (z : ℤ) (p : Point Ed25519) : Point Ed25519 :=
  match z with
  | (n : ℕ) => nsmul_Ed25519 n p
  | (Int.negSucc n) => -(nsmul_Ed25519 (n + 1) p)

instance : SMul ℕ (Point Ed25519) := ⟨nsmul_Ed25519⟩
instance : SMul ℤ (Point Ed25519) := ⟨zsmul_Ed25519⟩

/-! ### Group Law Lemmas -/

/-- Simplification lemma for add_coords with explicit pairs. -/
theorem add_coords_mk (C : EdwardsCurve F) (x₁ y₁ x₂ y₂ : F) :
    let lamVal := C.d * x₁ * x₂ * y₁ * y₂;
    add_coords C (x₁, y₁) (x₂, y₂) =
      ((x₁ * y₂ + y₁ * x₂) / (1 + lamVal), (y₁ * y₂ - C.a * x₁ * x₂) / (1 - lamVal)) := rfl

/-- The x-coordinate of p + q on Ed25519. Used for unfolding in specific proofs. -/
theorem add_x (p q : Point Ed25519) :
    (p + q).x = (p.x * q.y + p.y * q.x) / (1 + Ed25519.d * p.x * q.x * p.y * q.y) := rfl

/-- The y-coordinate of p + q on Ed25519. Used for unfolding in specific proofs. -/
theorem add_y (p q : Point Ed25519) :
    (p + q).y = (p.y * q.y - Ed25519.a * p.x * q.x) / (1 - Ed25519.d * p.x * q.x * p.y * q.y) := rfl

/-- The identity element (0, 1) is a left identity for addition. -/
theorem zero_add_Ed25519 (p : Point Ed25519) : (0 : Point Ed25519) + p = p := by
  ext
  · rw [add_x]; simp only [Ed25519, zero_x, zero_mul, zero_y, one_mul, zero_add, mul_zero, mul_one,
    add_zero, div_one]
  · rw [add_y]; simp only [Ed25519, zero_y, one_mul, zero_x, mul_zero, zero_mul, sub_zero, mul_one,
    div_one]

/-- The identity element (0, 1) is a right identity for addition. -/
theorem add_zero_Ed25519 (p : Point Ed25519) : p + (0 : Point Ed25519) = p := by
  ext
  · rw [add_x]; simp only [Ed25519, zero_y, mul_one, zero_x, mul_zero, add_zero, zero_mul, div_one]
  · rw [add_y]; simp only [Ed25519, zero_y, mul_one, neg_mul, one_mul, zero_x, mul_zero, sub_zero,
    zero_mul, div_one]

/-- Negation is a left inverse: -p + p = 0. -/
theorem neg_add_cancel_Ed25519 (p : Point Ed25519) : -p + p = (0 : Point Ed25519) := by
  have h : p.y^2 - p.x^2 = 1 + (d : CurveField) * p.x^2 * p.y^2 := by
    have := p.on_curve; simp only [Ed25519, neg_mul, one_mul] at this; linear_combination this
  have : 1 + (d : CurveField) * p.x^2 * p.y^2 ≠ 0 := calc
    1 + d * p.x^2 * p.y^2 = 1 - d * (-p.x) * p.x * p.y * p.y := by ring
    _ ≠ 0 := (Ed25519.denomsNeZero (-p) p).2
  ext
  · rw [add_x, neg_x, neg_y]; ring_nf; rfl
  · have := calc (p.y * p.y - -1 * (-p.x) * p.x) / (1 - d * (-p.x) * p.x * p.y * p.y)
      _ = (p.y^2 - p.x^2) / (1 + d * p.x^2 * p.y^2) := by ring_nf
      _ = 1 := by rw [h]; grind
    rw [add_y]; simp only [Ed25519, zero_y]
    omega

/-- Addition is commutative. -/
theorem add_comm_Ed25519 (p q : Point Ed25519) : p + q = q + p := by
  ext <;> simp only [add_x, add_y] <;> ring

/-- nsmul satisfies the successor property (for AddCommGroup). -/
theorem nsmul_succ_Ed25519 (n : ℕ) (p : Point Ed25519) :
    nsmul_Ed25519 (n + 1) p = nsmul_Ed25519 n p + p := by
  rw [add_comm_Ed25519]; rfl

/-- zsmul satisfies the successor property. -/
theorem zsmul_succ_Ed25519 (n : ℕ) (p : Point Ed25519) :
    zsmul_Ed25519 (Int.ofNat n.succ) p = zsmul_Ed25519 (Int.ofNat n) p + p := by
  simp only [zsmul_Ed25519]
  induction n with
  | zero =>
    simp only [nsmul_Ed25519]
    -- Goal: p + 0 = 0 + p
    rw [add_zero_Ed25519, zero_add_Ed25519]
  | succ k _ih =>
    simp only [nsmul_Ed25519]
    rw [add_comm_Ed25519]

/-! ### Denominator clearing helpers for the associativity proof -/

private theorem frac_congr {a b N Dn c : F} (hc : c ≠ 0)
    (ha : a * c = N) (hb : b * c = Dn) : a / b = N / Dn := by
  rw [← ha, ← hb, mul_div_mul_right _ _ hc]

/-- Clear the inner denominators in `x ((P₁ + P₂) + P₃)`. -/
private theorem clear_add (D u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    (u / B * Y + s / E * X) / (1 + D * (u / B) * X * (s / E) * Y)
      = (u * E * Y + s * B * X) / (B * E + D * u * s * X * Y) :=
  frac_congr (mul_ne_zero hB hE) (by field_simp) (by field_simp)

/-- Clear the inner denominators in `y ((P₁ + P₂) + P₃)`. -/
private theorem clear_sub (D a u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    (s / E * Y - a * (u / B) * X) / (1 - D * (u / B) * X * (s / E) * Y)
      = (s * B * Y - a * u * E * X) / (B * E - D * u * s * X * Y) :=
  frac_congr (mul_ne_zero hB hE) (by field_simp) (by field_simp)

/-- Clear the inner denominators in `x (P₁ + (P₂ + P₃))`. -/
private theorem clear_add' (D u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    (X * (s / E) + Y * (u / B)) / (1 + D * X * (u / B) * Y * (s / E))
      = (X * s * B + Y * u * E) / (B * E + D * u * s * X * Y) :=
  frac_congr (mul_ne_zero hB hE) (by field_simp) (by field_simp)

/-- Clear the inner denominators in `y (P₁ + (P₂ + P₃))`. -/
private theorem clear_sub' (D a u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    (Y * (s / E) - a * X * (u / B)) / (1 - D * X * (u / B) * Y * (s / E))
      = (Y * s * B - a * X * u * E) / (B * E - D * u * s * X * Y) :=
  frac_congr (mul_ne_zero hB hE) (by field_simp) (by field_simp)

private theorem den_add (D u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    B * E + D * u * s * X * Y = (1 + D * (u / B) * X * (s / E) * Y) * (B * E) := by
  field_simp

private theorem den_sub (D u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    B * E - D * u * s * X * Y = (1 - D * (u / B) * X * (s / E) * Y) * (B * E) := by
  field_simp

private theorem den_add' (D u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    B * E + D * u * s * X * Y = (1 + D * X * (u / B) * Y * (s / E)) * (B * E) := by
  field_simp

private theorem den_sub' (D u s B E X Y : F) (hB : B ≠ 0) (hE : E ≠ 0) :
    B * E - D * u * s * X * Y = (1 - D * X * (u / B) * Y * (s / E)) * (B * E) := by
  field_simp

/-- Addition on Ed25519 is associative: (p + q) + r = p + (q + r).

**Reference**: Hales, Thomas and Raya, Rodrigo.
"Formal Proof of the Group Law for Edwards Elliptic Curves".
Automated Reasoning (IJCAR 2020), pp. 254-269.
https://doi.org/10.1007/978-3-030-51054-1_15

The proof clears the nested denominators of both associations (justified by
`Ed25519.denomsNeZero`, which needs `d` to be a nonsquare) and then discharges the two
resulting polynomial identities with explicit ideal-membership certificates against the
three curve equations `c1`, `c2`, `c3`.  Each certificate has 16 monomials per cofactor.
They were produced by Gröbner reduction: the polynomials underlying `p.on_curve`,
`q.on_curve` and `r.on_curve` have pairwise coprime leading monomials `xᵢ² yᵢ²`, hence form
a Gröbner basis, and reducing each obligation against it terminates at zero. -/
theorem add_assoc_Ed25519 (p q r : Point Ed25519) : p + q + r = p + (q + r) := by
  have ha : Ed25519.a = (-1 : CurveField) := rfl
  have c1 := p.on_curve
  have c2 := q.on_curve
  have c3 := r.on_curve
  rw [ha] at c1 c2 c3
  obtain ⟨hB, hE⟩ := Ed25519.denomsNeZero p q
  obtain ⟨hB2, hE2⟩ := Ed25519.denomsNeZero q r
  obtain ⟨hL1, hL2⟩ := Ed25519.denomsNeZero (p + q) r
  obtain ⟨hR1, hR2⟩ := Ed25519.denomsNeZero p (q + r)
  rw [add_x p q, add_y p q] at hL1 hL2
  rw [add_x q r, add_y q r] at hR1 hR2
  have hDLx : (1 + Ed25519.d * p.x * q.x * p.y * q.y) *
      (1 - Ed25519.d * p.x * q.x * p.y * q.y) +
      Ed25519.d * (p.x * q.y + p.y * q.x) * (p.y * q.y - Ed25519.a * p.x * q.x) * r.x * r.y
        ≠ 0 := by
    rw [den_add _ _ _ _ _ _ _ hB hE]; exact mul_ne_zero hL1 (mul_ne_zero hB hE)
  have hDLy : (1 + Ed25519.d * p.x * q.x * p.y * q.y) *
      (1 - Ed25519.d * p.x * q.x * p.y * q.y) -
      Ed25519.d * (p.x * q.y + p.y * q.x) * (p.y * q.y - Ed25519.a * p.x * q.x) * r.x * r.y
        ≠ 0 := by
    rw [den_sub _ _ _ _ _ _ _ hB hE]; exact mul_ne_zero hL2 (mul_ne_zero hB hE)
  have hDRx : (1 + Ed25519.d * q.x * r.x * q.y * r.y) *
      (1 - Ed25519.d * q.x * r.x * q.y * r.y) +
      Ed25519.d * (q.x * r.y + q.y * r.x) * (q.y * r.y - Ed25519.a * q.x * r.x) * p.x * p.y
        ≠ 0 := by
    rw [den_add' _ _ _ _ _ _ _ hB2 hE2]; exact mul_ne_zero hR1 (mul_ne_zero hB2 hE2)
  have hDRy : (1 + Ed25519.d * q.x * r.x * q.y * r.y) *
      (1 - Ed25519.d * q.x * r.x * q.y * r.y) -
      Ed25519.d * (q.x * r.y + q.y * r.x) * (q.y * r.y - Ed25519.a * q.x * r.x) * p.x * p.y
        ≠ 0 := by
    rw [den_sub' _ _ _ _ _ _ _ hB2 hE2]; exact mul_ne_zero hR2 (mul_ne_zero hB2 hE2)
  ext
  · rw [add_x (p + q) r, add_x p q, add_y p q, clear_add _ _ _ _ _ _ _ hB hE,
      add_x p (q + r), add_x q r, add_y q r, clear_add' _ _ _ _ _ _ _ hB2 hE2,
      div_eq_div_iff hDLx hDRx, ha]
    linear_combination
      (p.y * q.x^3 * q.y^4 * r.x^2 * r.y * Ed25519.d^2
        + p.y * q.x^4 * q.y^3 * r.x * r.y^2 * Ed25519.d^2
        - p.x * q.x^3 * q.y^4 * r.x * r.y^2 * Ed25519.d^2
        - p.x * q.x^4 * q.y^3 * r.x^2 * r.y * Ed25519.d^2
        - p.y * q.x * q.y^4 * r.x^2 * r.y * Ed25519.d
        - p.y * q.x^2 * q.y^3 * r.x^3 * Ed25519.d
        + p.y * q.x^3 * q.y^2 * r.y^3 * Ed25519.d
        + p.y * q.x^4 * q.y * r.x * r.y^2 * Ed25519.d
        + p.x * q.x * q.y^4 * r.x * r.y^2 * Ed25519.d
        + p.x * q.x^2 * q.y^3 * r.y^3 * Ed25519.d
        - p.x * q.x^3 * q.y^2 * r.x^3 * Ed25519.d
        - p.x * q.x^4 * q.y * r.x^2 * r.y * Ed25519.d
        - p.y * q.x^2 * q.y^3 * r.x * Ed25519.d
        - p.y * q.x^3 * q.y^2 * r.y * Ed25519.d
        - p.x * q.x^2 * q.y^3 * r.y * Ed25519.d
        - p.x * q.x^3 * q.y^2 * r.x * Ed25519.d) * c1 +
      (p.y^3 * q.x * q.y^2 * r.x^2 * r.y * Ed25519.d
        + p.y^3 * q.x^2 * q.y * r.x * r.y^2 * Ed25519.d
        - p.x * p.y^2 * q.x * q.y^2 * r.x^3 * Ed25519.d
        - p.x * p.y^2 * q.x^2 * q.y * r.y^3 * Ed25519.d
        - p.x^2 * p.y * q.x * q.y^2 * r.y^3 * Ed25519.d
        - p.x^2 * p.y * q.x^2 * q.y * r.x^3 * Ed25519.d
        + p.x^3 * q.x * q.y^2 * r.x * r.y^2 * Ed25519.d
        + p.x^3 * q.x^2 * q.y * r.x^2 * r.y * Ed25519.d
        - p.y * q.x * q.y^2 * r.x^2 * r.y * Ed25519.d
        - p.y * q.x^2 * q.y * r.x * r.y^2 * Ed25519.d
        + p.x * q.x * q.y^2 * r.x * r.y^2 * Ed25519.d
        + p.x * q.x^2 * q.y * r.x^2 * r.y * Ed25519.d
        - p.x * p.y^2 * q.x * q.y^2 * r.x * Ed25519.d
        + p.x * p.y^2 * q.x^2 * q.y * r.y * Ed25519.d
        + p.x^2 * p.y * q.x * q.y^2 * r.y * Ed25519.d
        - p.x^2 * p.y * q.x^2 * q.y * r.x * Ed25519.d) * c2 +
      (p.x * p.y^2 * q.x^3 * q.y^4 * r.x * Ed25519.d^2
        - p.x * p.y^2 * q.x^4 * q.y^3 * r.y * Ed25519.d^2
        - p.x^2 * p.y * q.x^3 * q.y^4 * r.y * Ed25519.d^2
        + p.x^2 * p.y * q.x^4 * q.y^3 * r.x * Ed25519.d^2
        - p.y^3 * q.x^2 * q.y^3 * r.x * Ed25519.d
        - p.y^3 * q.x^3 * q.y^2 * r.y * Ed25519.d
        - p.x * p.y^2 * q.x * q.y^4 * r.x * Ed25519.d
        - p.x * p.y^2 * q.x^4 * q.y * r.y * Ed25519.d
        + p.x^2 * p.y * q.x * q.y^4 * r.y * Ed25519.d
        + p.x^2 * p.y * q.x^4 * q.y * r.x * Ed25519.d
        + p.x^3 * q.x^2 * q.y^3 * r.y * Ed25519.d
        + p.x^3 * q.x^3 * q.y^2 * r.x * Ed25519.d
        + p.y * q.x^2 * q.y^3 * r.x * Ed25519.d
        + p.y * q.x^3 * q.y^2 * r.y * Ed25519.d
        + p.x * q.x^2 * q.y^3 * r.y * Ed25519.d
        + p.x * q.x^3 * q.y^2 * r.x * Ed25519.d) * c3
  · rw [add_y (p + q) r, add_x p q, add_y p q, clear_sub _ _ _ _ _ _ _ _ hB hE,
      add_y p (q + r), add_x q r, add_y q r, clear_sub' _ _ _ _ _ _ _ _ hB2 hE2,
      div_eq_div_iff hDLy hDRy, ha]
    linear_combination
      (-p.y * q.x^3 * q.y^4 * r.x * r.y^2 * Ed25519.d^2
        - p.y * q.x^4 * q.y^3 * r.x^2 * r.y * Ed25519.d^2
        + p.x * q.x^3 * q.y^4 * r.x^2 * r.y * Ed25519.d^2
        + p.x * q.x^4 * q.y^3 * r.x * r.y^2 * Ed25519.d^2
        + p.y * q.x * q.y^4 * r.x * r.y^2 * Ed25519.d
        + p.y * q.x^2 * q.y^3 * r.y^3 * Ed25519.d
        - p.y * q.x^3 * q.y^2 * r.x^3 * Ed25519.d
        - p.y * q.x^4 * q.y * r.x^2 * r.y * Ed25519.d
        - p.x * q.x * q.y^4 * r.x^2 * r.y * Ed25519.d
        - p.x * q.x^2 * q.y^3 * r.x^3 * Ed25519.d
        + p.x * q.x^3 * q.y^2 * r.y^3 * Ed25519.d
        + p.x * q.x^4 * q.y * r.x * r.y^2 * Ed25519.d
        - p.y * q.x^2 * q.y^3 * r.y * Ed25519.d
        - p.y * q.x^3 * q.y^2 * r.x * Ed25519.d
        - p.x * q.x^2 * q.y^3 * r.x * Ed25519.d
        - p.x * q.x^3 * q.y^2 * r.y * Ed25519.d) * c1 +
      (-p.y^3 * q.x * q.y^2 * r.x * r.y^2 * Ed25519.d
        - p.y^3 * q.x^2 * q.y * r.x^2 * r.y * Ed25519.d
        + p.x * p.y^2 * q.x * q.y^2 * r.y^3 * Ed25519.d
        + p.x * p.y^2 * q.x^2 * q.y * r.x^3 * Ed25519.d
        + p.x^2 * p.y * q.x * q.y^2 * r.x^3 * Ed25519.d
        + p.x^2 * p.y * q.x^2 * q.y * r.y^3 * Ed25519.d
        - p.x^3 * q.x * q.y^2 * r.x^2 * r.y * Ed25519.d
        - p.x^3 * q.x^2 * q.y * r.x * r.y^2 * Ed25519.d
        + p.y * q.x * q.y^2 * r.x * r.y^2 * Ed25519.d
        + p.y * q.x^2 * q.y * r.x^2 * r.y * Ed25519.d
        - p.x * q.x * q.y^2 * r.x^2 * r.y * Ed25519.d
        - p.x * q.x^2 * q.y * r.x * r.y^2 * Ed25519.d
        - p.x * p.y^2 * q.x * q.y^2 * r.y * Ed25519.d
        + p.x * p.y^2 * q.x^2 * q.y * r.x * Ed25519.d
        + p.x^2 * p.y * q.x * q.y^2 * r.x * Ed25519.d
        - p.x^2 * p.y * q.x^2 * q.y * r.y * Ed25519.d) * c2 +
      (p.x * p.y^2 * q.x^3 * q.y^4 * r.y * Ed25519.d^2
        - p.x * p.y^2 * q.x^4 * q.y^3 * r.x * Ed25519.d^2
        - p.x^2 * p.y * q.x^3 * q.y^4 * r.x * Ed25519.d^2
        + p.x^2 * p.y * q.x^4 * q.y^3 * r.y * Ed25519.d^2
        - p.y^3 * q.x^2 * q.y^3 * r.y * Ed25519.d
        - p.y^3 * q.x^3 * q.y^2 * r.x * Ed25519.d
        - p.x * p.y^2 * q.x * q.y^4 * r.y * Ed25519.d
        - p.x * p.y^2 * q.x^4 * q.y * r.x * Ed25519.d
        + p.x^2 * p.y * q.x * q.y^4 * r.x * Ed25519.d
        + p.x^2 * p.y * q.x^4 * q.y * r.y * Ed25519.d
        + p.x^3 * q.x^2 * q.y^3 * r.x * Ed25519.d
        + p.x^3 * q.x^3 * q.y^2 * r.y * Ed25519.d
        + p.y * q.x^2 * q.y^3 * r.y * Ed25519.d
        + p.y * q.x^3 * q.y^2 * r.x * Ed25519.d
        + p.x * q.x^2 * q.y^3 * r.x * Ed25519.d
        + p.x * q.x^3 * q.y^2 * r.y * Ed25519.d) * c3

/-- The Ed25519 curve points form an additive abelian group. -/
instance : AddCommGroup (Point Ed25519) where
  add := Add.add
  add_assoc := add_assoc_Ed25519
  zero := 0
  zero_add := zero_add_Ed25519
  add_zero := add_zero_Ed25519
  nsmul := nsmul_Ed25519
  neg := Neg.neg
  zsmul := zsmul_Ed25519
  neg_add_cancel := neg_add_cancel_Ed25519
  add_comm := add_comm_Ed25519
  nsmul_succ := nsmul_succ_Ed25519
  zsmul_succ' := zsmul_succ_Ed25519

/-- Helper lemma to expose the addition formula without unfolding the whole structure. -/
theorem add_def (p1 p2 : Point Ed25519) :
    (p1 + p2).x = (add_coords Ed25519 (p1.x, p1.y) (p2.x, p2.y)).1 ∧
    (p1 + p2).y = (add_coords Ed25519 (p1.x, p1.y) (p2.x, p2.y)).2 := by
  exact Prod.mk_inj.mp rfl

/-- Binary scalar multiplication equals the standard linear scalar multiplication. -/
theorem binary_nsmul_Ed25519_eq (n : ℕ) (q : Point Ed25519) :
    binary_nsmul_Ed25519 n q = n • q := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold binary_nsmul_Ed25519
    split_ifs
    · simp_all
    · have : n / 2 < n := by omega
      conv_rhs => rw [show n = n / 2 + n / 2 + 1 from by omega]
      simp [ih _ this, add_nsmul]
    · have : n / 2 < n := by omega
      conv_rhs => rw [show n = n / 2 + n / 2 from by omega]
      simp [ih _ this, add_nsmul]

end Edwards

end Solanalib.Math.Curve25519Dalek
