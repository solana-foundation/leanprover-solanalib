import Solanalib.Math.Curve25519Dalek.Basic
import Solanalib.Specs.Curve25519Dalek.FieldElement51

/-!
# Field interpretation of the direct 51-bit implementation

The radix interpretation and weak reduction argument adapt the existing Dalek development.
The value is interpreted in the same certified field used by its Edwards and Ristretto groups.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 255

/-- Interpret the five source field limbs in radix `2^51`. -/
def Field51_as_Nat (value : FieldElement51) : Nat :=
  ∑ i : Fin 5, 2^(51 * i.val) * value.limbs[i]

/-- The existing coordinate field interpretation for the direct implementation. -/
def fieldToField (value : FieldElement51) : Edwards.CurveField := Field51_as_Nat value

/-- The explicit five-term radix polynomial. -/
theorem field51_value_eq (value : FieldElement51) :
    Field51_as_Nat value = (value.limbs[0]'(by decide)) +
      2^51 * (value.limbs[1]'(by decide)) + 2^102 * (value.limbs[2]'(by decide)) +
      2^153 * (value.limbs[3]'(by decide)) + 2^204 * (value.limbs[4]'(by decide)) := by
  simp only [Field51_as_Nat, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  norm_num only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Fin.val_zero, Fin.val_succ,
    Fin.reduceFinMk, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
  ring

/-- An in-range source word is unchanged by the explicit truncation. -/
theorem field51_word_eq (value : Nat) (bounded : value < 2^64) :
    FieldElement51.word value = value := Nat.mod_eq_of_lt bounded

private theorem following_limb_bound (lowSource carrySource : Nat)
    (bounded : carrySource < 2^64) :
    FieldElement51.low lowSource + (carrySource >>> 51) < 2^52 := by
  simp only [FieldElement51.low, Nat.shiftRight_eq_div_pow]
  omega

private theorem first_limb_bound (lowSource carrySource : Nat)
    (bounded : carrySource < 2^64) :
    FieldElement51.low lowSource + (carrySource >>> 51) * 19 < 2^52 := by
  simp only [FieldElement51.low, Nat.shiftRight_eq_div_pow]
  omega

/-- Transfer five explicit limb bounds to the source representation. -/
theorem field51_ofLimbs_bounded (bits a0 a1 a2 a3 a4 : Nat)
    (h0 : a0 < 2^bits) (h1 : a1 < 2^bits) (h2 : a2 < 2^bits)
    (h3 : a3 < 2^bits) (h4 : a4 < 2^bits) :
    FieldElement51.Bounded bits (FieldElement51.ofLimbs a0 a1 a2 a3 a4) := by
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4

/-- Exact carry formulas for the source weak reduction of five machine words. -/
theorem field51_reduce_eq (a : FieldElement51) (bounded : a.Bounded 64) :
    FieldElement51.reduce a.limbs = FieldElement51.ofLimbs
      (FieldElement51.low (a.limbs[0]'(by decide)) + ((a.limbs[4]'(by decide)) >>> 51) * 19)
      (FieldElement51.low (a.limbs[1]'(by decide)) + ((a.limbs[0]'(by decide)) >>> 51))
      (FieldElement51.low (a.limbs[2]'(by decide)) + ((a.limbs[1]'(by decide)) >>> 51))
      (FieldElement51.low (a.limbs[3]'(by decide)) + ((a.limbs[2]'(by decide)) >>> 51))
      (FieldElement51.low (a.limbs[4]'(by decide)) + ((a.limbs[3]'(by decide)) >>> 51)) := by
  have h0 : (a.limbs[0]'(by decide)) < 2^64 := bounded 0
  have h1 : (a.limbs[1]'(by decide)) < 2^64 := bounded 1
  have h2 : (a.limbs[2]'(by decide)) < 2^64 := bounded 2
  have h3 : (a.limbs[3]'(by decide)) < 2^64 := bounded 3
  have h4 : (a.limbs[4]'(by decide)) < 2^64 := bounded 4
  unfold FieldElement51.reduce
  rw [field51_word_eq _ h0, field51_word_eq _ h1, field51_word_eq _ h2,
    field51_word_eq _ h3, field51_word_eq _ h4]
  dsimp only
  rw [field51_word_eq _ (Nat.lt_trans (first_limb_bound _ _ h4) (by decide : 2^52 < 2^64)),
    field51_word_eq _ (Nat.lt_trans (following_limb_bound _ _ h0) (by decide : 2^52 < 2^64)),
    field51_word_eq _ (Nat.lt_trans (following_limb_bound _ _ h1) (by decide : 2^52 < 2^64)),
    field51_word_eq _ (Nat.lt_trans (following_limb_bound _ _ h2) (by decide : 2^52 < 2^64)),
    field51_word_eq _ (Nat.lt_trans (following_limb_bound _ _ h3) (by decide : 2^52 < 2^64))]

/-- Weak reduction restores the limb bound needed by subsequent source operations. -/
theorem field51_reduce_bounded (a : FieldElement51) (bounded : a.Bounded 64) :
    (FieldElement51.reduce a.limbs).Bounded 52 := by
  rw [field51_reduce_eq a bounded]
  exact field51_ofLimbs_bounded 52 _ _ _ _ _ (first_limb_bound _ _ (bounded 4))
    (following_limb_bound _ _ (bounded 0)) (following_limb_bound _ _ (bounded 1))
    (following_limb_bound _ _ (bounded 2)) (following_limb_bound _ _ (bounded 3))

/-- The weak carry chain subtracts an exact multiple of the field prime. -/
theorem field51_reduce_accounting (a : FieldElement51) (bounded : a.Bounded 64) :
    Field51_as_Nat (FieldElement51.reduce a.limbs) +
      p * ((a.limbs[4]'(by decide)) / 2^51) = Field51_as_Nat a := by
  have split0 := Nat.mod_add_div (a.limbs[0]'(by decide)) (2^51)
  have split1 := Nat.mod_add_div (a.limbs[1]'(by decide)) (2^51)
  have split2 := Nat.mod_add_div (a.limbs[2]'(by decide)) (2^51)
  have split3 := Nat.mod_add_div (a.limbs[3]'(by decide)) (2^51)
  have split4 := Nat.mod_add_div (a.limbs[4]'(by decide)) (2^51)
  rw [field51_reduce_eq a bounded, field51_value_eq, field51_value_eq]
  simp only [FieldElement51.ofLimbs, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  simp only [FieldElement51.low, Nat.shiftRight_eq_div_pow]
  dsimp only [p]
  omega

/-- The direct weak reduction preserves the coordinate field value. -/
theorem field51_reduce_value (a : FieldElement51) (bounded : a.Bounded 64) :
    fieldToField (FieldElement51.reduce a.limbs) = fieldToField a := by
  have accounting := field51_reduce_accounting a bounded
  have cast := congrArg (fun n : Nat => (n : Edwards.CurveField)) accounting
  simpa only [fieldToField, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero] using cast

/-- The same weak reduction keeps the represented integer below twice the field prime. -/
theorem field51_reduce_lt_twice_prime (a : FieldElement51) (bounded : a.Bounded 64) :
    Field51_as_Nat (FieldElement51.reduce a.limbs) < 2 * p := by
  have h0 : (a.limbs[0]'(by decide)) < 2^64 := bounded 0
  have h1 : (a.limbs[1]'(by decide)) < 2^64 := bounded 1
  have h2 : (a.limbs[2]'(by decide)) < 2^64 := bounded 2
  have h3 : (a.limbs[3]'(by decide)) < 2^64 := bounded 3
  have h4 : (a.limbs[4]'(by decide)) < 2^64 := bounded 4
  rw [field51_reduce_eq a bounded, field51_value_eq]
  simp only [FieldElement51.ofLimbs, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  simp only [FieldElement51.low, Nat.shiftRight_eq_div_pow]
  dsimp only [p]
  omega

/-- Widen a mathematical limb bound without changing the stored representation. -/
theorem field51_bounded_mono {a : FieldElement51} {m n : Nat}
    (bounded : a.Bounded m) (width : m ≤ n) : a.Bounded n := by
  intro i
  exact lt_of_lt_of_le (bounded i) (Nat.pow_le_pow_right (by decide) width)

/-- Radix interpretation of five explicitly supplied limbs. -/
theorem field51_ofLimbs_value (a0 a1 a2 a3 a4 : Nat) :
    Field51_as_Nat (FieldElement51.ofLimbs a0 a1 a2 a3 a4) =
      a0 + 2^51 * a1 + 2^102 * a2 + 2^153 * a3 + 2^204 * a4 := by
  simp only [field51_value_eq, FieldElement51.ofLimbs, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]

end Solanalib.Math.Curve25519Dalek
