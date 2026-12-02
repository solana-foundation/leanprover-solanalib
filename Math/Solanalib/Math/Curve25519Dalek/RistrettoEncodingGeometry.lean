import Solanalib.Math.Curve25519Dalek.RistrettoDecodeGeometry

/-!
# Ristretto encoding geometry

Pure compression identities adapted from the existing Dalek development. The
new subgroup and zero-class consequences include every even Edwards point.
-/

namespace Solanalib.Math.Curve25519Dalek
namespace curve25519_dalek.math

open Edwards ZMod

/-- INVSQRT_A_MINUS_D: Constant used in compression rotation.
    Value: 544693...17578 -/
def invsqrt_a_minus_d : ZMod p :=
  54469307008909316920995813868745141605393597292927456921205312896311721017578

/-- Edwards a constant (-1) cast to the field. -/
def a_val : ZMod p := -1

/-! ### Compress Step Functions

Decomposition of `compress_pure` into individual step functions.
This avoids RAM blowup when unfolding the monolithic definition in proofs.
Each step function computes one intermediate value of the Ristretto ENCODE algorithm.
-/

/-- Phase 1: u1 = (1 + y)(1 - y) -/
def compress_u1 (P : Point Ed25519) : ZMod p :=
  (1 + P.y) * (1 - P.y)

/-- Phase 1: u2 = x * y -/
def compress_u2 (P : Point Ed25519) : ZMod p :=
  P.x * P.y

/-- Phase 2: invsqrt = 1/√(u1 · u2²) -/
def compress_invsqrt (P : Point Ed25519) : ZMod p :=
  (inv_sqrt_checked (compress_u1 P * (compress_u2 P)^2)).1

/-- Phase 3: den1 = invsqrt · u1 -/
def compress_den1 (P : Point Ed25519) : ZMod p :=
  compress_invsqrt P * compress_u1 P

/-- Phase 3: den2 = invsqrt · u2 -/
def compress_den2 (P : Point Ed25519) : ZMod p :=
  compress_invsqrt P * compress_u2 P

/-- Phase 3: z_inv = den1 · den2 · (x · y) -/
def compress_z_inv (P : Point Ed25519) : ZMod p :=
  compress_den1 P * compress_den2 P * (P.x * P.y)

/-- Phase 4: rotation flag = is_negative(x · y · z_inv) -/
def compress_rotate (P : Point Ed25519) : Bool :=
  is_negative (P.x * P.y * compress_z_inv P)

/-- Phase 5: x' = y · √(-1) if rotate, else x -/
def compress_x_prime (P : Point Ed25519) : ZMod p :=
  if compress_rotate P then P.y * sqrt_m1 else P.x

/-- Phase 5: y' = x · √(-1) if rotate, else y -/
def compress_y_prime (P : Point Ed25519) : ZMod p :=
  if compress_rotate P then P.x * sqrt_m1 else P.y

/-- Phase 5: den_inv = den1 · invsqrt_a_minus_d if rotate, else den2 -/
def compress_den_inv (P : Point Ed25519) : ZMod p :=
  if compress_rotate P then compress_den1 P * invsqrt_a_minus_d else compress_den2 P

/-- Phase 6: y_final with sign adjustment -/
def compress_y_final (P : Point Ed25519) : ZMod p :=
  if is_negative (compress_x_prime P * compress_z_inv P)
  then -(compress_y_prime P)
  else compress_y_prime P

/-- Phase 7: s = |den_inv · (1 - y_final)| -/
def compress_s (P : Point Ed25519) : ZMod p :=
  abs_edwards (compress_den_inv P * (1 - compress_y_final P))

/--
**Pure Mathematical Compression**
Encodes a Point P into a scalar s (https://ristretto.group/formulas/encoding.html).
Used to define the Canonical property.

Defined via step functions (`compress_u1`, `compress_u2`, ..., `compress_s`)
to enable incremental unfolding in proofs.
-/
def compress_pure (P : Point Ed25519) : Nat :=
  (compress_s P).val

lemma compress_s_sq (P : Point Ed25519) :
    compress_s P^2 = compress_den_inv P^2 * (1 - compress_y_final P)^2 := by
  unfold compress_s
  rw [abs_edwards_sq]
  ring

lemma compress_z_inv_eq_one (P : Point Ed25519)
    (hI : compress_invsqrt P^2 * (compress_u1 P * compress_u2 P^2) = 1) :
    compress_z_inv P = 1 := by
  unfold compress_z_inv compress_den1 compress_den2
  have h_mul :
      compress_invsqrt P * compress_u1 P * (compress_invsqrt P * compress_u2 P) * (P.x * P.y) =
        compress_invsqrt P^2 * (compress_u1 P * compress_u2 P^2) := by
    unfold compress_u2
    ring
  simpa only [h_mul] using hI

private lemma p_sub_one_lt : p - 1 < p := by decide

private lemma iad_sq_nat :
    54469307008909316920995813868745141605393597292927456921205312896311721017578^2 *
    (57896044618658097711785492504343953926634992332820282019728792003956564819948 -
     37095705934669439343138083508754565189542113879843219016388785533085940283555) % p = 1 := by
  decide

/-- invsqrt_a_minus_d² · (a - d) = 1. -/
lemma iad_sq : (invsqrt_a_minus_d : ZMod p)^2 * (a_val - (↑d : ZMod p)) = 1 := by
  unfold invsqrt_a_minus_d a_val d
  have h := iad_sq_nat
  unfold p at h
  have : (((54469307008909316920995813868745141605393597292927456921205312896311721017578
          : ℕ)^2 *
    (57896044618658097711785492504343953926634992332820282019728792003956564819948 -
     37095705934669439343138083508754565189542113879843219016388785533085940283555) :
      ℤ) : ZMod p) = 1 := by
    rw [← ZMod.intCast_mod _ p]
    decide
  push_cast at this; exact this

lemma compress_den_inv_cancel (P : Point Ed25519)
    (hI : compress_invsqrt P^2 * (compress_u1 P * compress_u2 P^2) = 1) :
    compress_den_inv P^2 * (1 - compress_y_final P^2) = 1 := by
  have h_curve : P.y^2 - P.x^2 = 1 + (↑d : ZMod p) * P.x^2 * P.y^2 := by
    have := P.on_curve
    simp only [Ed25519, neg_mul, one_mul] at this
    linear_combination this
  by_cases h_rot : compress_rotate P
  · have hD : compress_den_inv P = compress_invsqrt P * compress_u1 P * invsqrt_a_minus_d := by
      unfold compress_den_inv compress_den1
      rw [ite_eq_left h_rot]
    have h_yprime : compress_y_prime P = P.x * sqrt_m1 := by
      unfold compress_y_prime
      rw [ite_eq_left h_rot]
    have h_yf_sq : compress_y_final P^2 = -(P.x^2) := by
      unfold compress_y_final
      rw [h_yprime]
      split_ifs <;> simp only [neg_sq, mul_pow, sqrt_m1_sq] <;> ring
    have h_factor : compress_u1 P * (1 + P.x^2) =
        compress_u2 P^2 * (a_val - (↑d : ZMod p)) := by
      unfold compress_u1 compress_u2 a_val
      linear_combination -h_curve
    calc compress_den_inv P^2 * (1 - compress_y_final P^2)
        = (compress_invsqrt P * compress_u1 P * invsqrt_a_minus_d)^2 * (1 + P.x^2) := by
            rw [hD, h_yf_sq]
            ring
      _ = compress_invsqrt P^2 * compress_u1 P *
          (compress_u1 P * (1 + P.x^2)) * invsqrt_a_minus_d^2 := by ring
      _ = compress_invsqrt P^2 * compress_u1 P *
          (compress_u2 P^2 * (a_val - ↑d)) * invsqrt_a_minus_d^2 := by rw [h_factor]
      _ = (compress_invsqrt P^2 * (compress_u1 P * compress_u2 P^2)) *
          (invsqrt_a_minus_d^2 * (a_val - ↑d)) := by ring
      _ = 1 := by
          rw [hI, iad_sq]
          simp
  · have h_rot_false : compress_rotate P = false := by
      revert h_rot
      cases compress_rotate P <;> simp
    have hD : compress_den_inv P = compress_invsqrt P * compress_u2 P := by
      unfold compress_den_inv compress_den2
      rw [h_rot_false, ite_eq_right (by decide)]
    have h_yprime : compress_y_prime P = P.y := by
      unfold compress_y_prime
      rw [h_rot_false, ite_eq_right (by decide)]
    have h_yf_sq : compress_y_final P^2 = P.y^2 := by
      unfold compress_y_final
      rw [h_yprime]
      split_ifs <;> ring
    have h_u1_eq : 1 - compress_y_final P^2 = compress_u1 P := by
      rw [h_yf_sq]
      unfold compress_u1
      ring
    calc compress_den_inv P^2 * (1 - compress_y_final P^2)
        = (compress_invsqrt P * compress_u2 P)^2 * compress_u1 P := by
            rw [hD, h_u1_eq]
      _ = compress_invsqrt P^2 * (compress_u1 P * compress_u2 P^2) := by ring
      _ = 1 := hI

lemma compress_x_prime_sq (P : Point Ed25519) :
    compress_x_prime P^2 = if compress_rotate P then -(P.y^2) else P.x^2 := by
  unfold compress_x_prime
  split_ifs with h
  · rw [show (P.y * sqrt_m1)^2 = P.y^2 * sqrt_m1^2 from by ring, sqrt_m1_sq]
    ring
  · rfl

lemma compress_y_final_sq (P : Point Ed25519) :
    compress_y_final P^2 = if compress_rotate P then -(P.x^2) else P.y^2 := by
  unfold compress_y_final compress_y_prime
  split_ifs <;> ring_nf <;> rw [sqrt_m1_sq] <;> ring

lemma compress_canonical_on_curve (P : Point Ed25519) :
    a_val * compress_x_prime P^2 + compress_y_final P^2 =
      1 + (↑d : ZMod p) * compress_x_prime P^2 * compress_y_final P^2 := by
  have h_curve : P.y^2 - P.x^2 = 1 + (↑d : ZMod p) * P.x^2 * P.y^2 := by
    have := P.on_curve
    simp only [Ed25519, neg_mul, one_mul] at this
    linear_combination this
  rw [compress_x_prime_sq, compress_y_final_sq]
  dsimp only [a_val]
  split_ifs <;> linear_combination h_curve

lemma compress_canonical_eq (P : Point Ed25519) :
    compress_x_prime P^2 * (1 + (↑d : ZMod p) * compress_y_final P^2) =
      compress_y_final P^2 - 1 := by
  have h := compress_canonical_on_curve P
  dsimp only [a_val] at h
  linear_combination -h


/-- Every even Edwards point supplies the square needed by compression. -/
theorem isSquare_of_mem_twoE (P : twoE) : IsSquare (1 - P.val.y^2) := by
  obtain ⟨Q, hQ⟩ := mem_twoE.mp P.property
  rw [← hQ, add_y]
  have den_ne := (Ed25519.denomsNeZero Q Q).2
  have curve : Q.y^2 - Q.x^2 = 1 + Ed25519.d * Q.x^2 * Q.y^2 := by
    have eq := Q.on_curve
    change -1 * Q.x^2 + Q.y^2 = 1 + Ed25519.d * Q.x^2 * Q.y^2 at eq
    linear_combination eq
  have algebra :
      1 - ((Q.y * Q.y - Ed25519.a * Q.x * Q.x) /
        (1 - Ed25519.d * Q.x * Q.x * Q.y * Q.y))^2 =
      (-1) * (1 + Ed25519.d) *
        (2 * Q.x * Q.y / (1 - Ed25519.d * Q.x * Q.x * Q.y * Q.y))^2 := by
    change 1 - ((Q.y * Q.y - (-1) * Q.x * Q.x) / _)^2 = _
    rw [div_pow, div_pow]
    have split : 1 -
        (Q.y * Q.y - (-1) * Q.x * Q.x)^2 /
          (1 - Ed25519.d * Q.x * Q.x * Q.y * Q.y)^2 =
        ((1 - Ed25519.d * Q.x * Q.x * Q.y * Q.y)^2 -
          (Q.y * Q.y - (-1) * Q.x * Q.x)^2) /
          (1 - Ed25519.d * Q.x * Q.x * Q.y * Q.y)^2 := by
      rw [sub_div, div_self (pow_ne_zero 2 den_ne)]
    rw [split, ← mul_div_assoc]
    congr 1
    linear_combination -(1 + Ed25519.d * Q.x^2 * Q.y^2 + Q.y^2 - Q.x^2) * curve
  rw [algebra]
  exact (neg_one_is_square.mul one_add_d_isSquare).mul ⟨_, sq _⟩

/-- Degenerate compression inputs are exactly points on the coordinate axes. -/
theorem compress_arg_eq_zero_iff (P : Point Ed25519) :
    compress_u1 P * compress_u2 P^2 = 0 ↔ P.x = 0 ∨ P.y = 0 := by
  constructor
  · intro zero
    rcases mul_eq_zero.mp zero with h1 | h2
    · have square : P.y^2 = 1 := by
        dsimp only [compress_u1] at h1
        linear_combination -h1
      have hx : P.x^2 * (1 + Ed25519.d) = 0 := by
        have curve := P.on_curve
        change -1 * P.x^2 + P.y^2 = 1 + Ed25519.d * P.x^2 * P.y^2 at curve
        rw [square] at curve
        linear_combination -curve
      have dn : 1 + Ed25519.d ≠ 0 := by decide +kernel
      exact Or.inl (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_right dn))
    · exact mul_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro axis
    rcases axis with hx | hy
    · simp only [compress_u2, hx, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
    · simp only [compress_u2, hy, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]

/-- Compression returns zero on every degenerate representative, including all torsion. -/
theorem compress_s_eq_zero_of_arg_eq_zero (P : Point Ed25519)
    (zero : compress_u1 P * compress_u2 P^2 = 0) : compress_s P = 0 := by
  have root : compress_invsqrt P = 0 := by
    unfold compress_invsqrt
    rw [zero, inv_sqrt_checked_zero]
  simp only [compress_s, compress_den_inv, compress_den1, compress_den2, root, zero_mul,
    ite_self]
  simp only [abs_edwards, neg_zero, ite_self]

/-- Compression returns a nonzero field value whenever its argument is nonzero. -/
theorem compress_s_ne_zero_of_arg_ne_zero (P : twoE)
    (nonzero : compress_u1 P.val * compress_u2 P.val^2 ≠ 0) : compress_s P.val ≠ 0 := by
  have sq_u1 : IsSquare (compress_u1 P.val) := by
    have eq : compress_u1 P.val = 1 - P.val.y^2 := by unfold compress_u1; ring
    rw [eq]
    exact isSquare_of_mem_twoE P
  have root : compress_invsqrt P.val^2 *
      (compress_u1 P.val * compress_u2 P.val^2) = 1 :=
    inv_sqrt_checked_sq_mul _ (sq_u1.mul ⟨_, sq _⟩) nonzero
  have cancel := compress_den_inv_cancel P.val root
  have d_ne : compress_den_inv P.val ≠ 0 := by
    intro zero
    simp only [zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, zero_ne_one] at cancel
  have y_ne : 1 - compress_y_final P.val ≠ 0 := by
    intro zero
    have yf : compress_y_final P.val = 1 := (sub_eq_zero.mp zero).symm
    simp only [yf, one_pow, sub_self, mul_zero, zero_ne_one] at cancel
  intro zero
  have sq_zero := congrArg (fun x : CurveField => x^2) zero
  rw [compress_s_sq] at sq_zero
  exact mul_ne_zero (pow_ne_zero 2 d_ne) (pow_ne_zero 2 y_ne)
    (by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using sq_zero)

/-- A Ristretto encoding is zero exactly for the quotient identity, with no nonzero premise. -/
theorem compress_s_eq_zero_iff (P : twoE) : compress_s P.val = 0 ↔ mk P = 0 := by
  rw [ristretto_mk_zero_iff_axis, ← compress_arg_eq_zero_iff]
  constructor
  · intro zero
    by_contra nonzero
    exact compress_s_ne_zero_of_arg_ne_zero P nonzero zero
  · exact compress_s_eq_zero_of_arg_eq_zero P.val

end curve25519_dalek.math
end Solanalib.Math.Curve25519Dalek
