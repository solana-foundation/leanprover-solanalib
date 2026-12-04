import Solanalib.Math.Curve25519Dalek.FieldLogic

/-!
# Direct field exponentiation chains

The chain-square, chain-multiply and repeated-squaring arguments compose
proved direct field operations. Every source temporary is retained in the implementation.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

private theorem chain_sq {a r b : Edwards.CurveField} {e : Nat}
    (ha : a = r^e) (hb : b = a^2) : b = r^(2 * e) := by
  rw [hb, ha, ← pow_mul, Nat.mul_comm]

private theorem chain_mul {r a b c : Edwards.CurveField} {ea eb : Nat}
    (ha : a = r^ea) (hb : b = r^eb) (hc : c = a * b) : c = r^(ea + eb) := by
  rw [hc, ha, hb, pow_add]

private theorem chain_pow2k {r a b : Edwards.CurveField} {e k : Nat}
    (ha : a = r^e) (hb : b = a^(2^k)) : b = r^(e * 2^k) := by
  rw [hb, ha, ← pow_mul]

private theorem bound54 {a : FieldElement51} (ha : a.Bounded 52) : a.Bounded 54 :=
  field51_bounded_mono ha (by decide)

attribute [local irreducible] FieldElement51.square FieldElement51.mul FieldElement51.pow2k

/-- The actual source addition chain returns the two documented powers with bounded limbs. -/
theorem field51_pow22501_value (a : FieldElement51) (ha : a.Bounded 54) :
    (FieldElement51.pow22501 a).1.Bounded 52 ∧
      (FieldElement51.pow22501 a).2.Bounded 52 ∧
      fieldToField (FieldElement51.pow22501 a).1 = (fieldToField a)^(2^250 - 1) ∧
      fieldToField (FieldElement51.pow22501 a).2 = (fieldToField a)^11 := by
  let t0 := FieldElement51.square a
  have h_t0 : t0.Bounded 52 ∧ fieldToField t0 = (fieldToField a)^2 :=
    field51_square_value a ha
  let fe := FieldElement51.square t0
  have h_fe : fe.Bounded 52 ∧ fieldToField fe = (fieldToField t0)^2 :=
    field51_square_value t0 (bound54 h_t0.1)
  let t1 := FieldElement51.square fe
  have h_t1 : t1.Bounded 52 ∧ fieldToField t1 = (fieldToField fe)^2 :=
    field51_square_value fe (bound54 h_fe.1)
  let t2 := FieldElement51.mul a t1
  have h_t2 : t2.Bounded 52 ∧
      fieldToField t2 = fieldToField a * fieldToField t1 :=
    field51_mul_value a t1 ha (bound54 h_t1.1)
  let t3 := FieldElement51.mul t0 t2
  have h_t3 : t3.Bounded 52 ∧
      fieldToField t3 = fieldToField t0 * fieldToField t2 :=
    field51_mul_value t0 t2 (bound54 h_t0.1) (bound54 h_t2.1)
  let t4 := FieldElement51.square t3
  have h_t4 : t4.Bounded 52 ∧ fieldToField t4 = (fieldToField t3)^2 :=
    field51_square_value t3 (bound54 h_t3.1)
  let t5 := FieldElement51.mul t2 t4
  have h_t5 : t5.Bounded 52 ∧
      fieldToField t5 = fieldToField t2 * fieldToField t4 :=
    field51_mul_value t2 t4 (bound54 h_t2.1) (bound54 h_t4.1)
  let t6 := FieldElement51.pow2k t5 5
  have h_t6 : t6.Bounded 52 ∧
      fieldToField t6 = (fieldToField t5)^(2^5) :=
    field51_pow2k_value t5 (bound54 h_t5.1) 5
  let t7 := FieldElement51.mul t6 t5
  have h_t7 : t7.Bounded 52 ∧
      fieldToField t7 = fieldToField t6 * fieldToField t5 :=
    field51_mul_value t6 t5 (bound54 h_t6.1) (bound54 h_t5.1)
  let t8 := FieldElement51.pow2k t7 10
  have h_t8 : t8.Bounded 52 ∧
      fieldToField t8 = (fieldToField t7)^(2^10) :=
    field51_pow2k_value t7 (bound54 h_t7.1) 10
  let t9 := FieldElement51.mul t8 t7
  have h_t9 : t9.Bounded 52 ∧
      fieldToField t9 = fieldToField t8 * fieldToField t7 :=
    field51_mul_value t8 t7 (bound54 h_t8.1) (bound54 h_t7.1)
  let t10 := FieldElement51.pow2k t9 20
  have h_t10 : t10.Bounded 52 ∧
      fieldToField t10 = (fieldToField t9)^(2^20) :=
    field51_pow2k_value t9 (bound54 h_t9.1) 20
  let t11 := FieldElement51.mul t10 t9
  have h_t11 : t11.Bounded 52 ∧
      fieldToField t11 = fieldToField t10 * fieldToField t9 :=
    field51_mul_value t10 t9 (bound54 h_t10.1) (bound54 h_t9.1)
  let t12 := FieldElement51.pow2k t11 10
  have h_t12 : t12.Bounded 52 ∧
      fieldToField t12 = (fieldToField t11)^(2^10) :=
    field51_pow2k_value t11 (bound54 h_t11.1) 10
  let t13 := FieldElement51.mul t12 t7
  have h_t13 : t13.Bounded 52 ∧
      fieldToField t13 = fieldToField t12 * fieldToField t7 :=
    field51_mul_value t12 t7 (bound54 h_t12.1) (bound54 h_t7.1)
  let t14 := FieldElement51.pow2k t13 50
  have h_t14 : t14.Bounded 52 ∧
      fieldToField t14 = (fieldToField t13)^(2^50) :=
    field51_pow2k_value t13 (bound54 h_t13.1) 50
  let t15 := FieldElement51.mul t14 t13
  have h_t15 : t15.Bounded 52 ∧
      fieldToField t15 = fieldToField t14 * fieldToField t13 :=
    field51_mul_value t14 t13 (bound54 h_t14.1) (bound54 h_t13.1)
  let t16 := FieldElement51.pow2k t15 100
  have h_t16 : t16.Bounded 52 ∧
      fieldToField t16 = (fieldToField t15)^(2^100) :=
    field51_pow2k_value t15 (bound54 h_t15.1) 100
  let t17 := FieldElement51.mul t16 t15
  have h_t17 : t17.Bounded 52 ∧
      fieldToField t17 = fieldToField t16 * fieldToField t15 :=
    field51_mul_value t16 t15 (bound54 h_t16.1) (bound54 h_t15.1)
  let t18 := FieldElement51.pow2k t17 50
  have h_t18 : t18.Bounded 52 ∧
      fieldToField t18 = (fieldToField t17)^(2^50) :=
    field51_pow2k_value t17 (bound54 h_t17.1) 50
  let t19 := FieldElement51.mul t18 t13
  have h_t19 : t19.Bounded 52 ∧
      fieldToField t19 = fieldToField t18 * fieldToField t13 :=
    field51_mul_value t18 t13 (bound54 h_t18.1) (bound54 h_t13.1)
  have selfExp : fieldToField a = (fieldToField a)^1 := (pow_one _).symm
  have exp_t0 := chain_sq selfExp h_t0.2
  have exp_fe := chain_sq exp_t0 h_fe.2
  have exp_t1 := chain_sq exp_fe h_t1.2
  have exp_t2 := chain_mul selfExp exp_t1 h_t2.2
  have exp_t3 := chain_mul exp_t0 exp_t2 h_t3.2
  have exp_t4 := chain_sq exp_t3 h_t4.2
  have exp_t5 := chain_mul exp_t2 exp_t4 h_t5.2
  have exp_t6 := chain_pow2k exp_t5 h_t6.2
  have exp_t7 := chain_mul exp_t6 exp_t5 h_t7.2
  have exp_t8 := chain_pow2k exp_t7 h_t8.2
  have exp_t9 := chain_mul exp_t8 exp_t7 h_t9.2
  have exp_t10 := chain_pow2k exp_t9 h_t10.2
  have exp_t11 := chain_mul exp_t10 exp_t9 h_t11.2
  have exp_t12 := chain_pow2k exp_t11 h_t12.2
  have exp_t13 := chain_mul exp_t12 exp_t7 h_t13.2
  have exp_t14 := chain_pow2k exp_t13 h_t14.2
  have exp_t15 := chain_mul exp_t14 exp_t13 h_t15.2
  have exp_t16 := chain_pow2k exp_t15 h_t16.2
  have exp_t17 := chain_mul exp_t16 exp_t15 h_t17.2
  have exp_t18 := chain_pow2k exp_t17 h_t18.2
  have exp_t19 := chain_mul exp_t18 exp_t13 h_t19.2
  exact ⟨h_t19.1, h_t3.1, exp_t19, exp_t3⟩

attribute [local irreducible] FieldElement51.pow22501

private theorem pow_p58_source (a : FieldElement51) :
    FieldElement51.pow_p58 a =
      FieldElement51.mul a (FieldElement51.pow2k (FieldElement51.pow22501 a).1 2) := by
  cases pairEq : FieldElement51.pow22501 a
  simp only [FieldElement51.pow_p58, pairEq]

private theorem invert_source (a : FieldElement51) :
    FieldElement51.invert a = FieldElement51.mul
      (FieldElement51.pow2k (FieldElement51.pow22501 a).1 5) (FieldElement51.pow22501 a).2 := by
  cases pairEq : FieldElement51.pow22501 a
  simp only [FieldElement51.invert, pairEq]

/-- Completing the source chain for `(p - 5) / 8` computes that power exactly. -/
theorem field51_pow_p58_value (a : FieldElement51) (ha : a.Bounded 54) :
    (FieldElement51.pow_p58 a).Bounded 52 ∧
      fieldToField (FieldElement51.pow_p58 a) = (fieldToField a)^(2^252 - 3) := by
  have chain := field51_pow22501_value a ha
  have shifted : (FieldElement51.pow2k (FieldElement51.pow22501 a).1 2).Bounded 52 ∧
      fieldToField (FieldElement51.pow2k (FieldElement51.pow22501 a).1 2) =
        (fieldToField (FieldElement51.pow22501 a).1)^(2^2) :=
    field51_pow2k_value _ (bound54 chain.1) 2
  have product := field51_mul_value a _ ha (bound54 shifted.1)
  refine ⟨product.1, ?_⟩
  have shiftedExp := chain_pow2k chain.2.2.1 shifted.2
  have result := chain_mul (pow_one (fieldToField a)).symm shiftedExp product.2
  simpa only [pow_p58_source,
    show 1 + (2^250 - 1) * 2^2 = 2^252 - 3 from by decide] using result

private theorem pow_inverse (x : Edwards.CurveField) : x^(p - 2) = x⁻¹ := by
  by_cases zero : x = 0
  · rw [zero, zero_pow (by decide : p - 2 ≠ 0), inv_zero]
  · apply mul_right_cancel₀ zero
    rw [inv_mul_cancel₀ zero, ← pow_succ, show p - 2 + 1 = p - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one zero

/-- Source inversion is field inversion, including the source zero-to-zero behavior. -/
theorem field51_invert_value (a : FieldElement51) (ha : a.Bounded 54) :
    (FieldElement51.invert a).Bounded 52 ∧
      fieldToField (FieldElement51.invert a) = (fieldToField a)⁻¹ := by
  have chain := field51_pow22501_value a ha
  have shifted : (FieldElement51.pow2k (FieldElement51.pow22501 a).1 5).Bounded 52 ∧
      fieldToField (FieldElement51.pow2k (FieldElement51.pow22501 a).1 5) =
        (fieldToField (FieldElement51.pow22501 a).1)^(2^5) :=
    field51_pow2k_value _ (bound54 chain.1) 5
  have product := field51_mul_value _ (FieldElement51.pow22501 a).2
    (bound54 shifted.1) (bound54 chain.2.1)
  refine ⟨product.1, ?_⟩
  have shiftedExp := chain_pow2k chain.2.2.1 shifted.2
  have result := chain_mul shiftedExp chain.2.2.2 product.2
  have productExp : fieldToField (FieldElement51.invert a) = (fieldToField a)^(p - 2) := by
    simpa only [invert_source,
      show (2^250 - 1) * 2^5 + 11 = p - 2 from by decide] using result
  rw [productExp, pow_inverse]

end Solanalib.Math.Curve25519Dalek
