import Solanalib.Math.Curve25519Dalek.FieldProduct

/-!
# Direct serial field multiplication

The polynomial decomposition establishes the modular value of the product. The wrapping
arithmetic and carry stages follow the pure source transcription.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

private theorem mul_polynomial (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ) :
  (a0 +
  2^51 * a1 +
  2^(2 * 51) * a2 +
  2^(3 * 51) * a3 +
  2^(4 * 51) * a4) * (b0 +
  2^51 * b1 +
  2^(2 * 51) * b2 +
  2^(3 * 51) * b3 +
  2^(4 * 51) * b4)
  ≡ a0 * b0 +  a4 * (b1 * 19) +  a3 * (b2 * 19) + a2 * (b3 * 19) + a1 * (b4 * 19) +
    2^51 * ( a1 * b0 + a0 * b1 + a4 * (b2 * 19) +
    a3 * (b3 * 19) + a2 * (b4 * 19) ) +
    2^(2 * 51) * (
      a2 * b0 + a1 * b1 + a0 * b2 +
      a4 * (b3 * 19) + a3 * (b4 * 19)
      ) +
    2^(3 * 51) * (
      a3 * b0 + a2 * b1 + a1 * b2 +  a0 * b3 +
      a4 * (b4 * 19)
    ) +
    2^(4 * 51) * (
      a4 * b0 + a3 * b1 + a2 * b2 +  a1 * b3 + a0 * b4
    )
   [MOD p] := by
  have : (a0 +
  2^51 * a1 +
  2^(2 * 51) * a2 +
  2^(3 * 51) * a3 +
  2^(4 * 51) * a4) * (b0 +
  2^51 * b1 +
  2^(2 * 51) * b2 +
  2^(3 * 51) * b3 +
  2^(4 * 51) * b4) =
  (a0 * b0 +
  2^51 * (a1 * b0 + a0 * b1) +
  2^(2 * 51) * (a2 * b0 + a1 * b1 + a0 * b2) +
  2^(3 * 51) * (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) +
  2^(4 * 51) * (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4)) +
  2^(255) * ( (a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4) +
  2^51 * (a4 *  b2 + a3 * b3 + a2 * b4)  +
  2^(2 * 51) * ( a4 * b3 + a3 * b4) +
  2^(3 * 51) * (a4 * b4)) := by ring
  rw [this]
  have key : (2 : ℕ)^255 ≡ 19 [MOD p] := by
          unfold p
          rw [Nat.ModEq]
          norm_num
  have := Nat.ModEq.mul_right ( (a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4) +
  2^51 * (a4 *  b2 + a3 * b3 + a2 * b4)  +
  2^(2 * 51) * ( a4 * b3 + a3 * b4) +
  2^(3 * 51) * (a4 * b4)) key
  have := Nat.ModEq.add_left  (a0 * b0 +
  2^51 * (a1 * b0 + a0 * b1) +
  2^(2 * 51) * (a2 * b0 + a1 * b1 + a0 * b2) +
  2^(3 * 51) * (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) +
  2^(4 * 51) * (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4))  this
  apply Nat.ModEq.trans this
  have : a0 * b0 + 2^51 * (a1 * b0 + a0 * b1) + 2^(2 * 51) * (a2 * b0 + a1 * b1 + a0 * b2) +
        2^(3 * 51) * (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) +
      2^(4 * 51) * (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4) +
    19 *
      (a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4 + 2^51 * (a4 * b2 + a3 * b3 + a2 * b4) +
          2^(2 * 51) * (a4 * b3 + a3 * b4) +
        2^(3 * 51) * (a4 * b4)) =
        a0 * b0 + a4 * (b1 * 19) + a3 * (b2 * 19) + a2 * (b3 * 19) + a1 * (b4 * 19) +
          2^51 * (a1 * b0 + a0 * b1 + a4 * (b2 * 19) + a3 * (b3 * 19) + a2 * (b4 * 19)) +
        2^(2 * 51) * (a2 * b0 + a1 * b1 + a0 * b2 + a4 * (b3 * 19) + a3 * (b4 * 19)) +
      2^(3 * 51) * (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3 + a4 * (b4 * 19)) +
    2^(4 * 51) * (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4) := by ring
  rw [this]


private def rawMul (left right : FieldElement51) : FieldElement51 :=
  let a := left.limbs
  let b := right.limbs
  FieldElement51.ofLimbs
    (a[0] * b[0] + a[4] * (b[1] * 19) + a[3] * (b[2] * 19) +
      a[2] * (b[3] * 19) + a[1] * (b[4] * 19))
    (a[1] * b[0] + a[0] * b[1] + a[4] * (b[2] * 19) +
      a[3] * (b[3] * 19) + a[2] * (b[4] * 19))
    (a[2] * b[0] + a[1] * b[1] + a[0] * b[2] +
      a[4] * (b[3] * 19) + a[3] * (b[4] * 19))
    (a[3] * b[0] + a[2] * b[1] + a[1] * b[2] + a[0] * b[3] + a[4] * (b[4] * 19))
    (a[4] * b[0] + a[3] * b[1] + a[2] * b[2] + a[1] * b[3] + a[0] * b[4])

private theorem product_bound (a b : Nat) (ha : a < 2^54) (hb : b < 2^54) :
    a * b < 2^108 := by
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by norm_num)

private theorem scaled_product_bound (a b : Nat) (ha : a < 2^54) (hb : b < 2^54) :
    a * (b * 19) < 19 * 2^108 := by
  have := product_bound a b ha hb
  rw [← Nat.mul_assoc]
  omega

private theorem rawMul_bounds (a b : FieldElement51) (ha : a.Bounded 54)
    (hb : b.Bounded 54) :
    (∀ i : Fin 5, (rawMul a b).limbs[i] < 77 * 2^108) ∧
      ((rawMul a b).limbs[4]'(by decide)) < 5 * 2^108 := by
  have h0 : ((rawMul a b).limbs[0]'(by decide)) < 77 * 2^108 := by
    have p0 := product_bound (a.limbs[0]'(by decide))
      (b.limbs[0]'(by decide)) (ha 0) (hb 0)
    have p1 := scaled_product_bound (a.limbs[4]'(by decide))
      (b.limbs[1]'(by decide)) (ha 4) (hb 1)
    have p2 := scaled_product_bound (a.limbs[3]'(by decide))
      (b.limbs[2]'(by decide)) (ha 3) (hb 2)
    have p3 := scaled_product_bound (a.limbs[2]'(by decide))
      (b.limbs[3]'(by decide)) (ha 2) (hb 3)
    have p4 := scaled_product_bound (a.limbs[1]'(by decide))
      (b.limbs[4]'(by decide)) (ha 1) (hb 4)
    simp only [rawMul, FieldElement51.ofLimbs, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero]
    omega
  have h1 : ((rawMul a b).limbs[1]'(by decide)) < 59 * 2^108 := by
    have p0 := product_bound (a.limbs[1]'(by decide))
      (b.limbs[0]'(by decide)) (ha 1) (hb 0)
    have p1 := product_bound (a.limbs[0]'(by decide))
      (b.limbs[1]'(by decide)) (ha 0) (hb 1)
    have p2 := scaled_product_bound (a.limbs[4]'(by decide))
      (b.limbs[2]'(by decide)) (ha 4) (hb 2)
    have p3 := scaled_product_bound (a.limbs[3]'(by decide))
      (b.limbs[3]'(by decide)) (ha 3) (hb 3)
    have p4 := scaled_product_bound (a.limbs[2]'(by decide))
      (b.limbs[4]'(by decide)) (ha 2) (hb 4)
    simp only [rawMul, FieldElement51.ofLimbs, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    omega
  have h2 : ((rawMul a b).limbs[2]'(by decide)) < 41 * 2^108 := by
    have p0 := product_bound (a.limbs[2]'(by decide))
      (b.limbs[0]'(by decide)) (ha 2) (hb 0)
    have p1 := product_bound (a.limbs[1]'(by decide))
      (b.limbs[1]'(by decide)) (ha 1) (hb 1)
    have p2 := product_bound (a.limbs[0]'(by decide))
      (b.limbs[2]'(by decide)) (ha 0) (hb 2)
    have p3 := scaled_product_bound (a.limbs[4]'(by decide))
      (b.limbs[3]'(by decide)) (ha 4) (hb 3)
    have p4 := scaled_product_bound (a.limbs[3]'(by decide))
      (b.limbs[4]'(by decide)) (ha 3) (hb 4)
    simp only [rawMul, FieldElement51.ofLimbs, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    omega
  have h3 : ((rawMul a b).limbs[3]'(by decide)) < 23 * 2^108 := by
    have p0 := product_bound (a.limbs[3]'(by decide))
      (b.limbs[0]'(by decide)) (ha 3) (hb 0)
    have p1 := product_bound (a.limbs[2]'(by decide))
      (b.limbs[1]'(by decide)) (ha 2) (hb 1)
    have p2 := product_bound (a.limbs[1]'(by decide))
      (b.limbs[2]'(by decide)) (ha 1) (hb 2)
    have p3 := product_bound (a.limbs[0]'(by decide))
      (b.limbs[3]'(by decide)) (ha 0) (hb 3)
    have p4 := scaled_product_bound (a.limbs[4]'(by decide))
      (b.limbs[4]'(by decide)) (ha 4) (hb 4)
    simp only [rawMul, FieldElement51.ofLimbs, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    omega
  have h4 : ((rawMul a b).limbs[4]'(by decide)) < 5 * 2^108 := by
    have p0 := product_bound (a.limbs[4]'(by decide))
      (b.limbs[0]'(by decide)) (ha 4) (hb 0)
    have p1 := product_bound (a.limbs[3]'(by decide))
      (b.limbs[1]'(by decide)) (ha 3) (hb 1)
    have p2 := product_bound (a.limbs[2]'(by decide))
      (b.limbs[2]'(by decide)) (ha 2) (hb 2)
    have p3 := product_bound (a.limbs[1]'(by decide))
      (b.limbs[3]'(by decide)) (ha 1) (hb 3)
    have p4 := product_bound (a.limbs[0]'(by decide))
      (b.limbs[4]'(by decide)) (ha 0) (hb 4)
    simp only [rawMul, FieldElement51.ofLimbs, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    omega
  refine ⟨?_, h4⟩
  intro i
  fin_cases i
  · exact h0
  · change ((rawMul a b).limbs[1]'(by decide)) < 77 * 2^108
    omega
  · change ((rawMul a b).limbs[2]'(by decide)) < 77 * 2^108
    omega
  · change ((rawMul a b).limbs[3]'(by decide)) < 77 * 2^108
    omega
  · change ((rawMul a b).limbs[4]'(by decide)) < 77 * 2^108
    omega

private theorem rawMul_value (a b : FieldElement51) :
    fieldToField (rawMul a b) = fieldToField a * fieldToField b := by
  unfold fieldToField
  rw [← Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mpr
  simp only [rawMul, field51_value_eq]
  exact (mul_polynomial _ _ _ _ _ _ _ _ _ _).symm

private theorem mul_source (a b : FieldElement51) (ha : a.Bounded 54)
    (hb : b.Bounded 54) :
    FieldElement51.mul a b = FieldElement51.carryProduct
      ((rawMul a b).limbs[0]'(by decide)) ((rawMul a b).limbs[1]'(by decide))
      ((rawMul a b).limbs[2]'(by decide)) ((rawMul a b).limbs[3]'(by decide))
      ((rawMul a b).limbs[4]'(by decide)) := by
  have bounds := (rawMul_bounds a b ha hb).1
  have a0 : (a.limbs[0]'(by decide)) < 2^64 :=
    lt_trans (ha 0) (by decide : 2^54 < 2^64)
  have a1 : (a.limbs[1]'(by decide)) < 2^64 :=
    lt_trans (ha 1) (by decide : 2^54 < 2^64)
  have a2 : (a.limbs[2]'(by decide)) < 2^64 :=
    lt_trans (ha 2) (by decide : 2^54 < 2^64)
  have a3 : (a.limbs[3]'(by decide)) < 2^64 :=
    lt_trans (ha 3) (by decide : 2^54 < 2^64)
  have a4 : (a.limbs[4]'(by decide)) < 2^64 :=
    lt_trans (ha 4) (by decide : 2^54 < 2^64)
  have b0 : (b.limbs[0]'(by decide)) < 2^64 :=
    lt_trans (hb 0) (by decide : 2^54 < 2^64)
  have b1 : (b.limbs[1]'(by decide)) < 2^64 :=
    lt_trans (hb 1) (by decide : 2^54 < 2^64)
  have b2 : (b.limbs[2]'(by decide)) < 2^64 :=
    lt_trans (hb 2) (by decide : 2^54 < 2^64)
  have b3 : (b.limbs[3]'(by decide)) < 2^64 :=
    lt_trans (hb 3) (by decide : 2^54 < 2^64)
  have b4 : (b.limbs[4]'(by decide)) < 2^64 :=
    lt_trans (hb 4) (by decide : 2^54 < 2^64)
  have s1 : (b.limbs[1]'(by decide)) * 19 < 2^64 := by
    have limb : (b.limbs[1]'(by decide)) < 2^54 := hb 1
    omega
  have s2 : (b.limbs[2]'(by decide)) * 19 < 2^64 := by
    have limb : (b.limbs[2]'(by decide)) < 2^54 := hb 2
    omega
  have s3 : (b.limbs[3]'(by decide)) * 19 < 2^64 := by
    have limb : (b.limbs[3]'(by decide)) < 2^54 := hb 3
    omega
  have s4 : (b.limbs[4]'(by decide)) * 19 < 2^64 := by
    have limb : (b.limbs[4]'(by decide)) < 2^54 := hb 4
    omega
  unfold FieldElement51.mul
  simp only [FieldElement51.product]
  simp only [field51_word_eq (a.limbs[0]'(by decide)) a0,
    field51_word_eq (a.limbs[1]'(by decide)) a1,
    field51_word_eq (a.limbs[2]'(by decide)) a2,
    field51_word_eq (a.limbs[3]'(by decide)) a3,
    field51_word_eq (a.limbs[4]'(by decide)) a4,
    field51_word_eq (b.limbs[0]'(by decide)) b0,
    field51_word_eq (b.limbs[1]'(by decide)) b1,
    field51_word_eq (b.limbs[2]'(by decide)) b2,
    field51_word_eq (b.limbs[3]'(by decide)) b3,
    field51_word_eq (b.limbs[4]'(by decide)) b4,
    field51_word_eq ((b.limbs[1]'(by decide)) * 19) s1,
    field51_word_eq ((b.limbs[2]'(by decide)) * 19) s2,
    field51_word_eq ((b.limbs[3]'(by decide)) * 19) s3,
    field51_word_eq ((b.limbs[4]'(by decide)) * 19) s4]
  change FieldElement51.carryProduct
    (FieldElement51.wide ((rawMul a b).limbs[0]'(by decide)))
    (FieldElement51.wide ((rawMul a b).limbs[1]'(by decide)))
    (FieldElement51.wide ((rawMul a b).limbs[2]'(by decide)))
    (FieldElement51.wide ((rawMul a b).limbs[3]'(by decide)))
    (FieldElement51.wide ((rawMul a b).limbs[4]'(by decide))) = _
  have wideBound (i : Nat) (hi : i < 5) : (rawMul a b).limbs[i] < 2^128 := by
    have bounded : (rawMul a b).limbs[i] < 77 * 2^108 := bounds ⟨i, hi⟩
    omega
  rw [field51_wide_eq _ (wideBound 0 (by decide)), field51_wide_eq _ (wideBound 1 (by decide)),
    field51_wide_eq _ (wideBound 2 (by decide)), field51_wide_eq _ (wideBound 3 (by decide)),
    field51_wide_eq _ (wideBound 4 (by decide))]

/-- The direct serial multiplication returns bounded limbs and the product in the certified
coordinate field. This includes every wrapping multiplication, accumulation and carry. -/
theorem field51_mul_value (a b : FieldElement51) (ha : a.Bounded 54)
    (hb : b.Bounded 54) :
    (FieldElement51.mul a b).Bounded 52 ∧
      fieldToField (FieldElement51.mul a b) = fieldToField a * fieldToField b := by
  have bounds := rawMul_bounds a b ha hb
  rw [mul_source a b ha hb]
  have law := field51_carry_product_value
    ((rawMul a b).limbs[0]'(by decide)) ((rawMul a b).limbs[1]'(by decide))
    ((rawMul a b).limbs[2]'(by decide)) ((rawMul a b).limbs[3]'(by decide))
    ((rawMul a b).limbs[4]'(by decide))
    (bounds.1 0) (bounds.1 1) (bounds.1 2) (bounds.1 3) bounds.2
  refine ⟨law.1, ?_⟩
  rw [law.2]
  rw [← field51_value_eq]
  exact rawMul_value a b

end Solanalib.Math.Curve25519Dalek
