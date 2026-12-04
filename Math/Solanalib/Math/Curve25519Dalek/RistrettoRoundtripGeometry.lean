import Solanalib.Math.Curve25519Dalek.RistrettoEncodingGeometry
import Solanalib.Math.Curve25519Dalek.RistrettoQuotientGeometry

/-!
# Ristretto compression and decompression preserve the quotient

The inverse-root witness covers every even Edwards point, including all torsion
representatives of zero. Compression selects a canonical representative of the
same Ristretto class; no nonidentity assumption is required.
-/

namespace Solanalib.Math.Curve25519Dalek
namespace curve25519_dalek.math

open Edwards ZMod

private theorem compress_canonical_cross_products (P : Point Ed25519)
    (zinv : compress_z_inv P = 1) :
    abs_edwards (compress_x_prime P) * P.y = compress_y_final P * P.x ∨
      abs_edwards (compress_x_prime P) * P.x = compress_y_final P * P.y := by
  unfold compress_y_final abs_edwards
  rw [zinv, mul_one]
  by_cases rotate : compress_rotate P
  · right
    simp only [compress_x_prime, compress_y_prime, ite_eq_left rotate]
    split_ifs <;> ring
  · left
    simp only [compress_x_prime, compress_y_prime, ite_eq_right rotate]
    split_ifs <;> ring

set_option maxHeartbeats 400000 in
private theorem compress_roundtrip_geometry_aux (source : twoE) :
    let s := compress_s source.val
    let u1 := 1 + a_val * s^2
    let u2 := 1 - a_val * s^2
    let v := a_val * (d : CurveField) * u1^2 - u2^2
    ∃ Q : twoE, ∃ I : CurveField,
      mk Q = mk source ∧ I^2 * (v * u2^2) = 1 ∧
      Q.val.x = abs_edwards (2 * s * (I * u2)) ∧
      Q.val.y = u1 * (I * (I * u2) * v) ∧
      is_negative (Q.val.x * Q.val.y) = false ∧ Q.val.y ≠ 0 := by
  dsimp only
  let P := source.val
  have heven := isSquare_of_mem_twoE source
  by_cases h_degen : compress_u1 P * compress_u2 P^2 = 0
  · have h_s_zero : compress_s source.val = 0 :=
      compress_s_eq_zero_of_arg_eq_zero P h_degen
    have class_zero := (compress_s_eq_zero_iff source).mp h_s_zero
    rw [h_s_zero]
    refine ⟨0, invsqrt_a_minus_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mk, QuotientAddGroup.mk_zero] using class_zero.symm
    · convert iad_sq using 1
      unfold a_val
      ring
    · change (0 : CurveField) = abs_edwards _
      simp only [mul_zero, zero_mul, abs_edwards, neg_zero, ite_self]
    · change (1 : CurveField) = _
      have eq := iad_sq
      unfold a_val at eq ⊢
      linear_combination -eq
    · change is_negative ((0 : CurveField) * 1) = false
      simp only [zero_mul]
      rfl
    · exact one_ne_zero
  · -- NON-DEGENERATE CASE: compress_u1 P * compress_u2 P^2 ≠ 0
    -- Setup: extract non-zero conditions
    have h_u2_ne : compress_u2 P ≠ 0 := by
      intro h; exact h_degen (by rw [h, sq, mul_zero, mul_zero])
    -- IsSquare for compression argument
    have h_u1_sq : IsSquare (compress_u1 P) := by
      have : compress_u1 P = 1 - P.y^2 := by unfold compress_u1; ring
      rw [this]; exact heven
    have h_arg_sq : IsSquare (compress_u1 P * compress_u2 P^2) :=
      h_u1_sq.mul ⟨compress_u2 P, (sq _)⟩
    -- Compression invsqrt: I² * (u1 * u2²) = 1
    have h_I_sq : compress_invsqrt P^2 * (compress_u1 P * compress_u2 P^2) = 1 := by
      unfold compress_invsqrt; exact inv_sqrt_checked_sq_mul _ h_arg_sq h_degen
    -- KEY IDENTITY: D² · (1 - y_f²) = 1
    have h_den_cancel : compress_den_inv P^2 * (1 - compress_y_final P^2) = 1 :=
      compress_den_inv_cancel P h_I_sq
    -- From h_den_cancel, derive the Mobius identity
    have h_sigma_sq := compress_s_sq P
    have h_mobius : compress_s P^2 * (1 + compress_y_final P) = 1 - compress_y_final P := by
      rw [h_sigma_sq]
      have : compress_den_inv P^2 * (1 - compress_y_final P)^2 * (1 + compress_y_final P) =
          compress_den_inv P^2 * (1 - compress_y_final P^2) *
            (1 - compress_y_final P) := by ring
      rw [this, h_den_cancel]; ring
    -- === Use h_mobius + h_den_cancel to show decompress_step2 succeeds ===
    set σ := compress_s P
    set y_f := compress_y_final P with hyf_def
    set x' := compress_x_prime P with hx'_def
    -- Non-zero conditions from h_den_cancel
    have h_1_sub_yf_sq_ne : (1 : ZMod p) - y_f^2 ≠ 0 :=
      right_ne_zero_of_mul_eq_one h_den_cancel
    have h_1_sub_yf_sq_fact : (1 : ZMod p) - y_f^2 = (1 - y_f) * (1 + y_f) := by
      ring
    have h_1_plus_yf_ne : (1 : ZMod p) + y_f ≠ 0 := by
      intro h; apply h_1_sub_yf_sq_ne
      rw [h_1_sub_yf_sq_fact, h, mul_zero]
    have h_1_sub_yf_ne : (1 : ZMod p) - y_f ≠ 0 := by
      intro h; apply h_1_sub_yf_sq_ne
      rw [h_1_sub_yf_sq_fact, h, zero_mul]
    have h_den_inv_ne : compress_den_inv P ≠ 0 := by
      intro h; rw [h, zero_pow (by omega : 2 ≠ 0), zero_mul] at h_den_cancel
      exact zero_ne_one h_den_cancel
    have h_sigma_ne : σ ≠ 0 := by
      intro h; rw [h, zero_pow (by omega : 2 ≠ 0)] at h_sigma_sq
      exact (mul_ne_zero (pow_ne_zero 2 h_den_inv_ne) (pow_ne_zero 2 h_1_sub_yf_ne))
        h_sigma_sq.symm
    have h_xy_ne : P.x * P.y ≠ 0 := by
      simpa only [compress_u2] using h_u2_ne
    have h_px_ne : P.x ≠ 0 := left_ne_zero_of_mul h_xy_ne
    have h_py_ne : P.y ≠ 0 := right_ne_zero_of_mul h_xy_ne
    have h_sqrt_m1_ne : (sqrt_m1 : ZMod p) ≠ 0 := by
      intro h; have hsm := sqrt_m1_sq; rw [h, zero_pow (by omega : 2 ≠ 0)] at hsm
      exact (neg_ne_zero.mpr one_ne_zero) hsm.symm
    -- compress_z_inv P = 1
    have h_z_inv_one : compress_z_inv P = 1 := compress_z_inv_eq_one P h_I_sq
    -- On-curve identity for canonical coordinates
    have h_can : x'^2 * (1 + ↑d * y_f^2) = y_f^2 - 1 := by
      simpa only [hx'_def, hyf_def] using compress_canonical_eq P
    -- y_f ≠ 0
    have h_yf_ne : y_f ≠ 0 := by
      simp only [hyf_def]; unfold compress_y_final compress_y_prime
      split_ifs <;>
        [exact neg_ne_zero.mpr (mul_ne_zero h_px_ne h_sqrt_m1_ne);
         exact neg_ne_zero.mpr h_py_ne;
         exact mul_ne_zero h_px_ne h_sqrt_m1_ne;
         exact h_py_ne]
    -- Mobius reformulation: y_f * u2_dec = u1_dec
    have h_yf_u2 : y_f * (1 - a_val * σ^2) = 1 + a_val * σ^2 := by
      unfold a_val; linear_combination h_mobius
    have h_u2_dec_scale : (1 - a_val * σ^2) * (1 + y_f) = 2 := by
      unfold a_val
      linear_combination h_mobius
    -- Key identity: x'^2 * v_dec = 4 * σ^2
    -- (proved by clearing (1+y_f)^2 denominator using h_mobius + h_can)
    have h_xsq_v : x'^2 * (a_val * ↑d * (1 + a_val * σ^2)^2 -
        (1 - a_val * σ^2)^2) = 4 * σ^2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 h_1_plus_yf_ne)
      have h1 : (1 + a_val * σ^2) * (1 + y_f) = 2 * y_f := by
        unfold a_val; linear_combination -h_mobius
      have h_lhs : x'^2 * (a_val * ↑d * (1 + a_val * σ^2)^2 -
          (1 - a_val * σ^2)^2) * (1 + y_f)^2 =
          x'^2 * (a_val * ↑d * ((1 + a_val * σ^2) * (1 + y_f))^2 -
          ((1 - a_val * σ^2) * (1 + y_f))^2) := by ring
      rw [h_lhs, h1, h_u2_dec_scale]
      have h_rhs : 4 * σ^2 * (1 + y_f)^2 = 4 * (1 - y_f) * (1 + y_f) := by
        linear_combination 4 * (1 + y_f) * h_mobius
      rw [h_rhs]; unfold a_val
      linear_combination -4 * h_can
    -- W_dec and IsSquare/nonzero
    set v_dec := a_val * ↑d * (1 + a_val * σ^2)^2 - (1 - a_val * σ^2)^2
    set W_dec := v_dec * (1 - a_val * σ^2)^2
    have h2_ne : (2 : ZMod p) ≠ 0 :=
      haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
      ZMod.prime_ne_zero p 2 (by unfold p; norm_num)
    have h_v_ne : v_dec ≠ 0 := by
      intro h; rw [h, mul_zero] at h_xsq_v
      have : (2 * σ)^2 = 0 := by linear_combination -h_xsq_v
      exact mul_ne_zero h2_ne h_sigma_ne (sq_eq_zero_iff.mp this)
    have h_u2_dec_ne : (1 - a_val * σ^2 : ZMod p) ≠ 0 := by
      intro h
      rw [h, zero_mul] at h_u2_dec_scale
      exact h2_ne h_u2_dec_scale.symm
    have h_xsq_W : x'^2 * W_dec = (2 * σ * (1 - a_val * σ^2))^2 := by
      have : x'^2 * W_dec = (x'^2 * v_dec) * (1 - a_val * σ^2)^2 := by ring
      rw [this, h_xsq_v]; ring
    -- I_dec = x' / (2 * σ * u2_dec) satisfies I^2 * W = 1
    set I_dec := x' * (2 * σ * (1 - a_val * σ^2))⁻¹
    have h_denom_ne : (2 : ZMod p) * σ * (1 - a_val * σ^2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2_ne h_sigma_ne) h_u2_dec_ne
    have h_I_W : I_dec^2 * W_dec = 1 := by
      have hden := show I_dec = x' * (2 * σ * (1 - a_val * σ^2))⁻¹ from rfl
      have hden_inv_sq : (2 * σ * (1 - a_val * σ^2))⁻¹^2 *
          (2 * σ * (1 - a_val * σ^2))^2 = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h_denom_ne)]
      rw [hden, mul_pow,
          show x'^2 * (2 * σ * (1 - a_val * σ^2))⁻¹^2 * W_dec =
          (2 * σ * (1 - a_val * σ^2))⁻¹^2 * (x'^2 * W_dec) from by ring]
      rw [h_xsq_W, hden_inv_sq]
    -- hx: abs_edwards x' = abs_edwards(2*σ*(I*u2))
    have hx_eq : abs_edwards x' =
        abs_edwards (2 * σ * (I_dec * (1 - a_val * σ^2))) := by
      apply abs_edwards_eq_of_sq_eq
      apply mul_right_cancel₀ h_v_ne
      have : (2 * σ * (I_dec * (1 - a_val * σ^2)))^2 * v_dec =
          4 * σ^2 * (I_dec^2 * W_dec) := by ring
      rw [this, h_I_W, mul_one, h_xsq_v]
    -- hy: y_f = u1 * (I*(I*u2)*v)
    have hy_eq : y_f = (1 + a_val * σ^2) *
        (I_dec * (I_dec * (1 - a_val * σ^2)) * v_dec) := by
      apply mul_right_cancel₀ h_u2_dec_ne
      rw [h_yf_u2]
      have : (1 + a_val * σ^2) * (I_dec * (I_dec * (1 - a_val * σ^2)) * v_dec) *
          (1 - a_val * σ^2) =
          (1 + a_val * σ^2) * (I_dec^2 * W_dec) := by ring
      rw [this, h_I_W, mul_one]
    -- is_negative check: abs_edwards(x') * y_f = x' * y' in both sign cases
    have h_neg_ok : is_negative (abs_edwards x' * y_f) = false := by
      have h_t_eq : abs_edwards x' * y_f = x' * compress_y_prime P := by
        simp only [hyf_def, hx'_def]; unfold compress_y_final abs_edwards
        simp only [h_z_inv_one, mul_one]; split_ifs <;> ring
      rw [h_t_eq]
      by_cases h_rot : compress_rotate P
      · -- Rotate: x'*y' = -(P.x*P.y) → is_negative = false (since is_negative(xy)=true)
        have h_t : x' * compress_y_prime P = -(P.x * P.y * compress_z_inv P) := by
          simp only [hx'_def]; unfold compress_x_prime compress_y_prime
          rw [ite_eq_left h_rot, ite_eq_left h_rot, h_z_inv_one]
          rw [show P.y * sqrt_m1 * (P.x * sqrt_m1) = P.x * P.y * sqrt_m1^2 from by ring,
              sqrt_m1_sq]; ring
        rw [h_t]
        have h_neg_pos : is_negative (P.x * P.y * compress_z_inv P) = true := by
          unfold compress_rotate at h_rot; exact h_rot
        have h_xy_ne : P.x * P.y * compress_z_inv P ≠ 0 := by
          rw [h_z_inv_one, mul_one]; exact mul_ne_zero h_px_ne h_py_ne
        unfold is_negative at h_neg_pos ⊢
        rw [ZMod.neg_val, ite_eq_right h_xy_ne]
        have := ZMod.val_lt (P.x * P.y * compress_z_inv P)
        simp only [beq_iff_eq] at h_neg_pos ⊢; simp only [beq_eq_false_iff_ne, ne_eq,
          Nat.mod_two_not_eq_one]
        have hp_odd : p % 2 = 1 := by unfold p; norm_num
        omega
      · -- No-rotate: x'*y' = P.x*P.y → is_negative = false (since rotate=false)
        have h_rot_false : compress_rotate P = false := by
          revert h_rot; cases compress_rotate P <;> simp
        have h_t : x' * compress_y_prime P = P.x * P.y * compress_z_inv P := by
          simp only [hx'_def]; unfold compress_x_prime compress_y_prime
          rw [ite_eq_right (by rw [h_rot_false]; decide),
              ite_eq_right (by rw [h_rot_false]; decide),
              h_z_inv_one, mul_one]
        rw [h_t]; unfold compress_rotate at h_rot
        revert h_rot; cases is_negative (P.x * P.y * compress_z_inv P) <;> simp
    -- On-curve proof for the canonical point
    have h_on_curve : Ed25519.a * (abs_edwards x')^2 + y_f^2 =
        1 + Ed25519.d * (abs_edwards x')^2 * y_f^2 := by
      rw [abs_edwards_sq]
      change a_val * x'^2 + y_f^2 = 1 + (↑d : ZMod p) * x'^2 * y_f^2
      simpa only [hx'_def, hyf_def] using compress_canonical_on_curve P
    let pt_can : Point Ed25519 := ⟨abs_edwards x', y_f, h_on_curve⟩
    have even : pt_can ∈ twoE := by
      apply mem_twoE_of_isSquare
      change IsSquare (1 - y_f^2)
      rw [hy_eq]
      apply ristretto_decompress_square σ I_dec (1 + a_val * σ^2)
        (1 - a_val * σ^2) v_dec
      · unfold a_val; ring
      · unfold a_val; ring
      · exact h_I_W
    let Q : twoE := ⟨pt_can, even⟩
    refine ⟨Q, I_dec, ?_, h_I_W, hx_eq, hy_eq, h_neg_ok, h_yf_ne⟩
    apply (ristretto_mk_eq_iff_cross_products Q source).mpr
    exact compress_canonical_cross_products P h_z_inv_one

/-- Every compressed even point has a canonical decompression witness of the same
Ristretto class. The inverse root and all successful decoder guards are derived. -/
theorem compress_roundtrip_geometry (P : twoE) :
    let s := compress_s P.val
    let u1 := 1 - s^2
    let u2 := 1 + s^2
    let v := -(d : CurveField) * u1^2 - u2^2
    ∃ Q : twoE, ∃ I : CurveField,
      mk Q = mk P ∧ I^2 * (v * u2^2) = 1 ∧
      Q.val.x = abs_edwards (2 * s * (I * u2)) ∧
      Q.val.y = u1 * (I * (I * u2) * v) ∧
      is_negative (Q.val.x * Q.val.y) = false ∧ Q.val.y ≠ 0 := by
  simpa only [a_val, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg]
    using compress_roundtrip_geometry_aux P

end curve25519_dalek.math
end Solanalib.Math.Curve25519Dalek
