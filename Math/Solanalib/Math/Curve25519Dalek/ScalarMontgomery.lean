import Solanalib.Math.Curve25519Dalek.ScalarArithmetic

/-!
# Montgomery reduction for the direct scalar implementation

The telescoping carry identity is reused from the existing Dalek development. The word
truncations and unrolled rows below concern the direct pure functions in solanalib.
The input coefficient bound covers products of valid 52-bit limb representations.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 520

/-- The nine source rows telescope to the Montgomery identity. -/
private lemma montgomery_core_eq
  {B a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℤ}
  {n0 n1 n2 n3 n4 n5 n6 n7 : ℤ}
  {c0 c1 c2 c3 c4 : ℤ}
  {r0 r1 r2 r3 r4 : ℤ}
  {L0 L1 L2 L4 : ℤ}
  (eq0 : a0 + n0 * L0 = c0 * B)
  (eq1 : c0 + a1 + n0 * L1 + n1 * L0 = c1 * B)
  (eq2 : c1 + a2 + n0 * L2 + n1 * L1 + n2 * L0 = c2 * B)
  (eq3 : c2 + a3 + n1 * L2 + n2 * L1 + n3 * L0 = c3 * B)
  (eq4 : c3 + a4 + n0 * L4 + n2 * L2 + n3 * L1 + n4 * L0 = c4 * B)
  (eq5 : c4 + a5 + n1 * L4 + n3 * L2 + n4 * L1 = n5 * B + r0)
  (eq6 : n5 + a6 + n2 * L4 + n4 * L2 = n6 * B + r1)
  (eq7 : n6 + a7 + n3 * L4 = n7 * B + r2)
  (eq8 : n7 + a8 + n4 * L4 = r4 * B + r3)
:
  (a0 + a1 * B + a2 * B^2 + a3 * B^3 + a4 * B^4 +
    a5 * B^5 + a6 * B^6 + a7 * B^7 + a8 * B^8) +
      (n0 + n1 * B + n2 * B^2 + n3 * B^3 + n4 * B^4) *
      (L0 + L1 * B + L2 * B^2 + L4 * B^4)
    = (r0 + r1 * B + r2 * B^2 + r3 * B^3 + r4 * B^4) * B^5
:= by
  linear_combination eq0 + eq1 * B + eq2 * B^2 + eq3 * B^3 + eq4 * B^4 +
    eq5 * B^5 + eq6 * B^6 + eq7 * B^7 + eq8 * B^8

/-- The source factor cancels the low order digit modulo the limb radix. -/
theorem scalar52_lfactor_spec :
    (Scalar52.LFACTOR * (Scalar52.L.limbs[0]'(by decide)) + 1) % 2^52 = 0 := by
  decide +kernel

/-- Truncating both intermediate products to 64 bits preserves their low 52 bits. -/
theorem scalar52_montgomery_digit (sum : Nat) :
    Scalar52.low (Scalar52.word (Scalar52.word sum * Scalar52.LFACTOR)) =
      sum * Scalar52.LFACTOR % 2^52 := by
  have radixDivides : 2^52 ∣ 2^64 := by decide +kernel
  simp only [Scalar52.low, Scalar52.word, Nat.mod_mod_of_dvd _ radixDivides]
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ radixDivides, ← Nat.mul_mod]

private theorem montgomery_digit_cancels (sum digit : Nat)
    (defined : digit = sum * Scalar52.LFACTOR % 2^52) :
    (sum + digit * (Scalar52.L.limbs[0]'(by decide))) % 2^52 = 0 := by
  calc
    (sum + digit * (Scalar52.L.limbs[0]'(by decide))) % 2^52 =
        (sum + sum * Scalar52.LFACTOR * (Scalar52.L.limbs[0]'(by decide))) % 2^52 := by
      simp only [defined, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = (sum * (Scalar52.LFACTOR * (Scalar52.L.limbs[0]'(by decide)) + 1)) % 2^52 := by
      congr 1
      ring
    _ = 0 := by rw [Nat.mul_mod, scalar52_lfactor_spec]; simp

/-- Widened products of bounded source words are exact. -/
theorem scalar52_product_eq (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    Scalar52.product a b = a * b := by
  simp only [Scalar52.product, Scalar52.word, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Source products against the order digits stay below the row accumulation bound. -/
theorem scalar52_product_order (digit : Nat) (bounded : digit < 2^52)
    (i : Nat) (hi : i < 5) :
    Scalar52.product digit Scalar52.L.limbs[i] = digit * Scalar52.L.limbs[i] ∧
      Scalar52.product digit Scalar52.L.limbs[i] < 2^104 := by
  have orderBound : Scalar52.L.limbs[i] < 2^52 := scalar52_order_wf ⟨i, hi⟩
  have exactProduct := scalar52_product_eq digit Scalar52.L.limbs[i] (by omega) (by omega)
  refine ⟨exactProduct, ?_⟩
  rw [exactProduct]
  have productBound := Nat.mul_lt_mul_of_lt_of_lt bounded orderBound
  norm_num at productBound ⊢
  exact productBound

/-- A zeroing row cancels its low digit, with no loss in either machine-word truncation. -/
theorem scalar52_part1_spec (sum : Nat) (bounded : sum < 2^112) :
    (Scalar52.part1 sum).2 < 2^52 ∧ (Scalar52.part1 sum).1 < 2^61 ∧
      sum + (Scalar52.part1 sum).2 * (Scalar52.L.limbs[0]'(by decide)) =
        2^52 * (Scalar52.part1 sum).1 := by
  have wideSum : Scalar52.wide sum = sum := Nat.mod_eq_of_lt (by omega)
  let digit := sum * Scalar52.LFACTOR % 2^52
  have digitBound : digit < 2^52 := Nat.mod_lt _ (by decide)
  have product := scalar52_product_order digit digitBound 0 (by decide)
  have noWrap : sum + Scalar52.product digit (Scalar52.L.limbs[0]'(by decide)) < 2^128 := by
    have bound := product.2
    omega
  have split : Scalar52.part1 sum =
      ((sum + digit * (Scalar52.L.limbs[0]'(by decide))) / 2^52, digit) := by
    simp only [Scalar52.part1, wideSum, scalar52_montgomery_digit]
    change (Scalar52.wide (sum + Scalar52.product digit (Scalar52.L.limbs[0]'(by decide))) / 2^52,
      digit) = _
    rw [show Scalar52.wide (sum + Scalar52.product digit (Scalar52.L.limbs[0]'(by decide))) =
      sum + Scalar52.product digit (Scalar52.L.limbs[0]'(by decide)) from Nat.mod_eq_of_lt noWrap,
      product.1]
  rw [split]
  dsimp only
  refine ⟨digitBound, ?_, ?_⟩
  · have productBound : digit * (Scalar52.L.limbs[0]'(by decide)) < 2^104 := by
      simpa only [product.1] using product.2
    omega
  · have divisible := montgomery_digit_cancels sum digit rfl
    have division := Nat.mod_add_div (sum + digit * (Scalar52.L.limbs[0]'(by decide))) (2^52)
    omega

/-- An output row splits at bit 52; the final carry is small enough for a 64-bit word. -/
theorem scalar52_part2_spec (sum : Nat) (bounded : sum < 2^112) :
    (Scalar52.part2 sum).2 < 2^52 ∧ (Scalar52.part2 sum).1 < 2^60 ∧
      sum = (Scalar52.part2 sum).2 + 2^52 * (Scalar52.part2 sum).1 := by
  have wideSum : Scalar52.wide sum = sum := Nat.mod_eq_of_lt (by omega)
  have lowWord : Scalar52.low (Scalar52.word sum) = sum % 2^52 := by
    exact Nat.mod_mod_of_dvd _ (by decide : 2^52 ∣ 2^64)
  simp only [Scalar52.part2, wideSum, lowWord]
  constructor
  · exact Nat.mod_lt _ (by decide)
  · constructor
    · omega
    · exact (Nat.mod_add_div _ _).symm

private theorem part1_of_eq (sum carry digit : Nat) (bounded : sum < 2^112)
    (run : Scalar52.part1 sum = (carry, digit)) :
    digit < 2^52 ∧ carry < 2^61 ∧ sum + digit * (Scalar52.L.limbs[0]'(by decide)) = 2^52
      * carry := by
  simpa only [run] using scalar52_part1_spec sum bounded

private theorem part2_of_eq (sum carry digit : Nat) (bounded : sum < 2^112)
    (run : Scalar52.part2 sum = (carry, digit)) :
    digit < 2^52 ∧ carry < 2^60 ∧ sum = digit + 2^52 * carry := by
  simpa only [run] using scalar52_part2_spec sum bounded

private theorem row_input_bound1 {coefficient carry x : Nat}
    (ha : coefficient < 2^110) (hc : carry < 2^61) (hx : x < 2^104) :
    carry + coefficient + x < 2^112 := by omega

private theorem row_input_bound2 {coefficient carry x y : Nat}
    (ha : coefficient < 2^110) (hc : carry < 2^61)
    (hx : x < 2^104) (hy : y < 2^104) :
    carry + coefficient + x + y < 2^112 := by omega

private theorem row_input_bound {coefficient carry x y z : Nat}
    (ha : coefficient < 2^110) (hc : carry < 2^61)
    (hx : x < 2^104) (hy : y < 2^104) (hz : z < 2^104) :
    carry + coefficient + x + y + z < 2^112 := by omega

private theorem redc_bound {source factor result : Nat}
    (identity : source + factor * L = result * R)
    (sourceBound : source < R * L) (factorBound : factor < R) :
    result < 2 * L := by
  dsimp only [R, L] at identity sourceBound factorBound ⊢
  omega

private theorem ofLimbs_wf (a0 a1 a2 a3 a4 : Nat)
    (h0 : a0 < 2^52) (h1 : a1 < 2^52) (h2 : a2 < 2^52)
    (h3 : a3 < 2^52) (h4 : a4 < 2^52) :
    (Scalar52.ofLimbs a0 a1 a2 a3 a4).WF := by
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4

private theorem last_limb_bound (a0 a1 a2 a3 a4 : Nat)
    (bound : Scalar52_as_Nat (Scalar52.ofLimbs a0 a1 a2 a3 a4) < 2 * L) : a4 < 2^52 := by
  rw [scalar52_value_eq] at bound
  norm_num only [Scalar52.ofLimbs, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, L, Nat.reducePow] at bound
  omega

private theorem value_as_int (a : Scalar52) :
    (Scalar52_as_Nat a : Int) = ((a.limbs[0]'(by decide)) : Int) +
      ((a.limbs[1]'(by decide)) : Int) * (2^52 : Int) +
      ((a.limbs[2]'(by decide)) : Int) * (2^52 : Int)^2 +
        ((a.limbs[3]'(by decide)) : Int) * (2^52 : Int)^3 +
      ((a.limbs[4]'(by decide)) : Int) * (2^52 : Int)^4 := by
  rw [scalar52_value_eq]
  push_cast
  ring

private theorem wide_as_int (a : Vector Nat 9) :
    (Scalar52_wide_as_Nat a : Int) = (a[0] : Int) + (a[1] : Int) * (2^52 : Int) +
      (a[2] : Int) * (2^52 : Int)^2 + (a[3] : Int) * (2^52 : Int)^3 +
      (a[4] : Int) * (2^52 : Int)^4 + (a[5] : Int) * (2^52 : Int)^5 +
      (a[6] : Int) * (2^52 : Int)^6 + (a[7] : Int) * (2^52 : Int)^7 +
      (a[8] : Int) * (2^52 : Int)^8 := by
  simp only [Scalar52_wide_as_Nat, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  norm_num only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Fin.val_zero, Fin.val_succ,
    Fin.reduceFinMk, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
  push_cast
  ring

private theorem montgomery_rows_identity (limbs : Vector Nat 9)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 n0 n1 n2 n3 n4 r0 r1 r2 r3 : Nat)
    (bound0 : n0 < 2^52) (bound1 : n1 < 2^52) (bound2 : n2 < 2^52)
    (bound3 : n3 < 2^52) (bound4 : n4 < 2^52)
    (row0 : (limbs[0]'(by decide)) + n0 * (Scalar52.L.limbs[0]'(by decide)) = 2^52 * c0)
    (row1 : c0 + (limbs[1]'(by decide)) + Scalar52.product n0
      (Scalar52.L.limbs[1]'(by decide)) + n1 *
      (Scalar52.L.limbs[0]'(by decide)) = 2^52 * c1)
    (row2 : c1 + (limbs[2]'(by decide)) + Scalar52.product n0
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[1]'(by decide)) + n2 *
      (Scalar52.L.limbs[0]'(by decide)) = 2^52 * c2)
    (row3 : c2 + (limbs[3]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[1]'(by decide)) + n3 *
      (Scalar52.L.limbs[0]'(by decide)) = 2^52 * c3)
    (row4 : c3 + (limbs[4]'(by decide)) + Scalar52.product n0
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[1]'(by decide)) + n4 *
      (Scalar52.L.limbs[0]'(by decide)) = 2^52 * c4)
    (row5 : c4 + (limbs[5]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[1]'(by decide)) = r0 + 2^52 * c5)
    (row6 : c5 + (limbs[6]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[2]'(by decide)) = r1 + 2^52 * c6)
    (row7 : c6 + (limbs[7]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[4]'(by decide)) = r2 + 2^52 * c7)
    (row8 : c7 + (limbs[8]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[4]'(by decide)) = r3 + 2^52 * c8)
    : Scalar52_wide_as_Nat limbs +
        Scalar52_as_Nat (Scalar52.ofLimbs n0 n1 n2 n3 n4) * L =
          Scalar52_as_Nat (Scalar52.ofLimbs r0 r1 r2 r3 c8) * R := by
  let factor := Scalar52.ofLimbs n0 n1 n2 n3 n4
  let intermediate := Scalar52.ofLimbs r0 r1 r2 r3 c8
  have p01 := scalar52_product_order n0 bound0 1 (by decide)
  have p02 := scalar52_product_order n0 bound0 2 (by decide)
  have p04 := scalar52_product_order n0 bound0 4 (by decide)
  have p11 := scalar52_product_order n1 bound1 1 (by decide)
  have p12 := scalar52_product_order n1 bound1 2 (by decide)
  have p14 := scalar52_product_order n1 bound1 4 (by decide)
  have p21 := scalar52_product_order n2 bound2 1 (by decide)
  have p22 := scalar52_product_order n2 bound2 2 (by decide)
  have p24 := scalar52_product_order n2 bound2 4 (by decide)
  have p31 := scalar52_product_order n3 bound3 1 (by decide)
  have p32 := scalar52_product_order n3 bound3 2 (by decide)
  have p34 := scalar52_product_order n3 bound3 4 (by decide)
  have p41 := scalar52_product_order n4 bound4 1 (by decide)
  have p42 := scalar52_product_order n4 bound4 2 (by decide)
  have p44 := scalar52_product_order n4 bound4 4 (by decide)
  have e0 := row0
  rw [Nat.mul_comm (2^52) c0] at e0
  have eq0 : ((limbs[0]'(by decide)) : Int) + (n0 : Int) *
    ((Scalar52.L.limbs[0]'(by decide)) : Int) =
      (c0 : Int) * (2^52 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e0
  have e1 := row1
  rw [p01.1, Nat.mul_comm (2^52) c1] at e1
  have eq1 : (c0 : Int) + ((limbs[1]'(by decide)) : Int) + (n0 : Int) *
    ((Scalar52.L.limbs[1]'(by decide)) : Int) + (n1 : Int) *
    ((Scalar52.L.limbs[0]'(by decide)) : Int) =
      (c1 : Int) * (2^52 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e1
  have e2 := row2
  rw [p02.1, p11.1, Nat.mul_comm (2^52) c2] at e2
  have eq2 : (c1 : Int) + ((limbs[2]'(by decide)) : Int) + (n0 : Int) *
    ((Scalar52.L.limbs[2]'(by decide)) : Int) + (n1 : Int) *
    ((Scalar52.L.limbs[1]'(by decide)) : Int) + (n2 : Int) *
    ((Scalar52.L.limbs[0]'(by decide)) : Int) =
      (c2 : Int) * (2^52 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e2
  have e3 := row3
  rw [p12.1, p21.1, Nat.mul_comm (2^52) c3] at e3
  have eq3 : (c2 : Int) + ((limbs[3]'(by decide)) : Int) + (n1 : Int) *
    ((Scalar52.L.limbs[2]'(by decide)) : Int) + (n2 : Int) *
    ((Scalar52.L.limbs[1]'(by decide)) : Int) + (n3 : Int) *
    ((Scalar52.L.limbs[0]'(by decide)) : Int) =
      (c3 : Int) * (2^52 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e3
  have e4 := row4
  rw [p04.1, p22.1, p31.1, Nat.mul_comm (2^52) c4] at e4
  have eq4 : (c3 : Int) + ((limbs[4]'(by decide)) : Int) + (n0 : Int) *
    ((Scalar52.L.limbs[4]'(by decide)) : Int) + (n2 : Int) *
    ((Scalar52.L.limbs[2]'(by decide)) : Int) + (n3 : Int) *
    ((Scalar52.L.limbs[1]'(by decide)) : Int) + (n4 : Int) *
    ((Scalar52.L.limbs[0]'(by decide)) : Int) =
      (c4 : Int) * (2^52 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e4
  have e5 := row5
  rw [p14.1, p32.1, p41.1, Nat.add_comm r0 (2^52 * c5), Nat.mul_comm (2^52) c5] at e5
  have eq5 : (c4 : Int) + ((limbs[5]'(by decide)) : Int) + (n1 : Int) *
    ((Scalar52.L.limbs[4]'(by decide)) : Int) + (n3 : Int) *
    ((Scalar52.L.limbs[2]'(by decide)) : Int) + (n4 : Int) *
    ((Scalar52.L.limbs[1]'(by decide)) : Int) =
      (c5 : Int) * (2^52 : Int) + (r0 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e5
  have e6 := row6
  rw [p24.1, p42.1, Nat.add_comm r1 (2^52 * c6), Nat.mul_comm (2^52) c6] at e6
  have eq6 : (c5 : Int) + ((limbs[6]'(by decide)) : Int) + (n2 : Int) *
    ((Scalar52.L.limbs[4]'(by decide)) : Int) + (n4 : Int) *
    ((Scalar52.L.limbs[2]'(by decide)) : Int) =
      (c6 : Int) * (2^52 : Int) + (r1 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e6
  have e7 := row7
  rw [p34.1, Nat.add_comm r2 (2^52 * c7), Nat.mul_comm (2^52) c7] at e7
  have eq7 : (c6 : Int) + ((limbs[7]'(by decide)) : Int) + (n3 : Int) *
    ((Scalar52.L.limbs[4]'(by decide)) : Int) =
      (c7 : Int) * (2^52 : Int) + (r2 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e7
  have e8 := row8
  rw [p44.1, Nat.add_comm r3 (2^52 * c8), Nat.mul_comm (2^52) c8] at e8
  have eq8 : (c7 : Int) + ((limbs[8]'(by decide)) : Int) + (n4 : Int) *
    ((Scalar52.L.limbs[4]'(by decide)) : Int) =
      (c8 : Int) * (2^52 : Int) + (r3 : Int) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : Int)) e8
  have core := montgomery_core_eq eq0 eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8
  have identityInt : (Scalar52_wide_as_Nat limbs : Int) +
      (Scalar52_as_Nat factor : Int) * (L : Int) =
        (Scalar52_as_Nat intermediate : Int) * (R : Int) := by
    as_aux_lemma =>
      rw [wide_as_int, value_as_int factor, value_as_int intermediate]
      dsimp only [factor, intermediate, Scalar52.ofLimbs]
      norm_num only [Scalar52.L, Scalar52.ofLimbs, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_zero, List.getElem_cons_succ, L, R, Nat.cast_add,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at core ⊢
      exact core
  have identity : Scalar52_wide_as_Nat limbs + Scalar52_as_Nat factor * L =
      Scalar52_as_Nat intermediate * R := by exact_mod_cast identityInt
  exact identity


/-- A canonical output satisfying the scalar Montgomery congruence. -/
def MontgomeryResult (source : Nat) (result : Scalar52) : Prop :=
  Scalar52_as_Nat result < L ∧
    (Scalar52_as_Nat result : ZMod L) * (R : ZMod L) = (source : ZMod L)

private theorem montgomery_result_value (source r0 r1 r2 r3 r4 n0 n1 n2 n3 n4 : Nat)
    (r0Bound : r0 < 2^52) (r1Bound : r1 < 2^52)
    (r2Bound : r2 < 2^52) (r3Bound : r3 < 2^52)
    (n0Bound : n0 < 2^52) (n1Bound : n1 < 2^52) (n2Bound : n2 < 2^52)
    (n3Bound : n3 < 2^52) (n4Bound : n4 < 2^52)
    (identity : source + Scalar52_as_Nat (Scalar52.ofLimbs n0 n1 n2 n3 n4) * L =
      Scalar52_as_Nat (Scalar52.ofLimbs r0 r1 r2 r3 r4) * R)
    (canonical : source < R * L) :
    MontgomeryResult source (Scalar52.sub (Scalar52.ofLimbs r0 r1 r2 r3 r4) Scalar52.L) := by
  let intermediate := Scalar52.ofLimbs r0 r1 r2 r3 r4
  let factor := Scalar52.ofLimbs n0 n1 n2 n3 n4
  have factorWF : factor.WF :=
    ofLimbs_wf n0 n1 n2 n3 n4 n0Bound n1Bound n2Bound n3Bound n4Bound
  have factorBound := scalar52_value_bounded factor factorWF
  have intermediateBound := redc_bound identity canonical factorBound
  have intermediateWF : intermediate.WF :=
    ofLimbs_wf r0 r1 r2 r3 r4 r0Bound r1Bound r2Bound r3Bound
      (last_limb_bound r0 r1 r2 r3 r4 intermediateBound)
  have subLaw := scalar52_sub_order_value intermediate intermediateWF intermediateBound
  refine ⟨subLaw.1, ?_⟩
  rw [subLaw.2]
  have fieldEquation := congrArg (fun n : Nat => (n : ZMod L)) identity
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] using
    fieldEquation.symm


attribute [local irreducible] Scalar52.montgomery_reduce Scalar52.sub

/-- The direct nine-row reduction is canonical and satisfies the Montgomery field identity.
The coefficient bound covers multiplication of 52-bit limbs. The total-value bound is the
source requirement that makes its single final subtraction sufficient. -/
theorem scalar52_montgomery_reduce_value (limbs : Vector Nat 9)
    (bounded : ∀ i : Fin 9, limbs[i] < 2^110)
    (canonical : Scalar52_wide_as_Nat limbs < R * L) :
    MontgomeryResult (Scalar52_wide_as_Nat limbs) (Scalar52.montgomery_reduce limbs) := by
  have a0 : (limbs[0]'(by decide)) < 2^110 := bounded 0
  have a1 : (limbs[1]'(by decide)) < 2^110 := bounded 1
  have a2 : (limbs[2]'(by decide)) < 2^110 := bounded 2
  have a3 : (limbs[3]'(by decide)) < 2^110 := bounded 3
  have a4 : (limbs[4]'(by decide)) < 2^110 := bounded 4
  have a5 : (limbs[5]'(by decide)) < 2^110 := bounded 5
  have a6 : (limbs[6]'(by decide)) < 2^110 := bounded 6
  have a7 : (limbs[7]'(by decide)) < 2^110 := bounded 7
  have a8 : (limbs[8]'(by decide)) < 2^110 := bounded 8
  have input0 : (limbs[0]'(by decide)) < 2^112 := by
    exact Nat.lt_trans a0 (by decide)
  generalize carry0 : ((Scalar52.part1 ((limbs[0]'(by decide))))).1 = c0
  generalize digit0 : ((Scalar52.part1 ((limbs[0]'(by decide))))).2 = n0
  have step0 : (Scalar52.part1 ((limbs[0]'(by decide)))) = (c0, n0) := Prod.ext carry0 digit0
  have h0 := part1_of_eq ((limbs[0]'(by decide))) c0 n0 input0 step0
  have p01 := scalar52_product_order n0 h0.1 1 (by decide)
  have p02 := scalar52_product_order n0 h0.1 2 (by decide)
  have p04 := scalar52_product_order n0 h0.1 4 (by decide)
  have input1 : c0 + (limbs[1]'(by decide)) + Scalar52.product n0
    (Scalar52.L.limbs[1]'(by decide)) < 2^112 := by
    exact row_input_bound1 a1 h0.2.1
      p01.2
  generalize carry1 : ((Scalar52.part1 (c0 + (limbs[1]'(by decide)) + Scalar52.product
    n0 (Scalar52.L.limbs[1]'(by decide))))).1 = c1
  generalize digit1 : ((Scalar52.part1 (c0 + (limbs[1]'(by decide)) + Scalar52.product
    n0 (Scalar52.L.limbs[1]'(by decide))))).2 = n1
  have step1 : (Scalar52.part1 (c0 + (limbs[1]'(by decide)) + Scalar52.product n0
    (Scalar52.L.limbs[1]'(by decide)))) = (c1, n1) := Prod.ext carry1 digit1
  have h1 := part1_of_eq (c0 + (limbs[1]'(by decide)) + Scalar52.product n0
    (Scalar52.L.limbs[1]'(by decide))) c1 n1 input1 step1
  have p11 := scalar52_product_order n1 h1.1 1 (by decide)
  have p12 := scalar52_product_order n1 h1.1 2 (by decide)
  have p14 := scalar52_product_order n1 h1.1 4 (by decide)
  have input2 : c1 + (limbs[2]'(by decide)) + Scalar52.product n0
    (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n1
    (Scalar52.L.limbs[1]'(by decide)) < 2^112 := by
    exact row_input_bound2 a2 h1.2.1
      p02.2 p11.2
  generalize carry2 : ((Scalar52.part1 (c1 + (limbs[2]'(by decide)) + Scalar52.product
    n0 (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n1
    (Scalar52.L.limbs[1]'(by decide))))).1 = c2
  generalize digit2 : ((Scalar52.part1 (c1 + (limbs[2]'(by decide)) + Scalar52.product
    n0 (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n1
    (Scalar52.L.limbs[1]'(by decide))))).2 = n2
  have step2 : (Scalar52.part1 (c1 + (limbs[2]'(by decide)) + Scalar52.product n0
    (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n1
    (Scalar52.L.limbs[1]'(by decide)))) = (c2, n2) := Prod.ext carry2 digit2
  have h2 := part1_of_eq (c1 + (limbs[2]'(by decide)) + Scalar52.product n0
    (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n1
    (Scalar52.L.limbs[1]'(by decide))) c2 n2 input2 step2
  as_aux_lemma =>
    have p21 := scalar52_product_order n2 h2.1 1 (by decide)
    have p22 := scalar52_product_order n2 h2.1 2 (by decide)
    have p24 := scalar52_product_order n2 h2.1 4 (by decide)
    have input3 : c2 + (limbs[3]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[1]'(by decide)) < 2^112 := by
      exact row_input_bound2 a3 h2.2.1
        p12.2 p21.2
    generalize carry3 : ((Scalar52.part1 (c2 + (limbs[3]'(by decide)) + Scalar52.product
      n1 (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[1]'(by decide))))).1 = c3
    generalize digit3 : ((Scalar52.part1 (c2 + (limbs[3]'(by decide)) + Scalar52.product
      n1 (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[1]'(by decide))))).2 = n3
    have step3 : (Scalar52.part1 (c2 + (limbs[3]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[1]'(by decide)))) = (c3, n3) := Prod.ext carry3 digit3
    have h3 := part1_of_eq (c2 + (limbs[3]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[1]'(by decide))) c3 n3 input3 step3
    have p31 := scalar52_product_order n3 h3.1 1 (by decide)
    have p32 := scalar52_product_order n3 h3.1 2 (by decide)
    have p34 := scalar52_product_order n3 h3.1 4 (by decide)
    have input4 : c3 + (limbs[4]'(by decide)) + Scalar52.product n0
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[1]'(by decide)) < 2^112 := by
      exact row_input_bound a4 h3.2.1
        p04.2 p22.2 p31.2
    generalize carry4 : ((Scalar52.part1 (c3 + (limbs[4]'(by decide)) + Scalar52.product
      n0 (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[1]'(by decide))))).1 = c4
    generalize digit4 : ((Scalar52.part1 (c3 + (limbs[4]'(by decide)) + Scalar52.product
      n0 (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[1]'(by decide))))).2 = n4
    have step4 : (Scalar52.part1 (c3 + (limbs[4]'(by decide)) + Scalar52.product n0
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[1]'(by decide)))) = (c4, n4) := Prod.ext carry4 digit4
    have h4 := part1_of_eq (c3 + (limbs[4]'(by decide)) + Scalar52.product n0
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n2
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[1]'(by decide))) c4 n4 input4 step4
    have p41 := scalar52_product_order n4 h4.1 1 (by decide)
    have p42 := scalar52_product_order n4 h4.1 2 (by decide)
    have p44 := scalar52_product_order n4 h4.1 4 (by decide)
    have input5 : c4 + (limbs[5]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[1]'(by decide)) < 2^112 := by
      exact row_input_bound a5 h4.2.1
        p14.2 p32.2 p41.2
    generalize carry5 : ((Scalar52.part2 (c4 + (limbs[5]'(by decide)) + Scalar52.product
      n1 (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[1]'(by decide))))).1 = c5
    generalize digit5 : ((Scalar52.part2 (c4 + (limbs[5]'(by decide)) + Scalar52.product
      n1 (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[1]'(by decide))))).2 = r0
    have step5 : (Scalar52.part2 (c4 + (limbs[5]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[1]'(by decide)))) = (c5, r0) := Prod.ext carry5 digit5
    have h5 := part2_of_eq (c4 + (limbs[5]'(by decide)) + Scalar52.product n1
      (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n3
      (Scalar52.L.limbs[2]'(by decide)) + Scalar52.product n4
      (Scalar52.L.limbs[1]'(by decide))) c5 r0 input5 step5
    as_aux_lemma =>
      have input6 : c5 + (limbs[6]'(by decide)) + Scalar52.product n2
        (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[2]'(by decide)) < 2^112 := by
        exact row_input_bound2 a6 (Nat.lt_trans h5.2.1 (by decide : 2^60 < 2^61))
          p24.2 p42.2
      generalize carry6 : ((Scalar52.part2 (c5 + (limbs[6]'(by decide)) +
        Scalar52.product n2 (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[2]'(by decide))))).1 = c6
      generalize digit6 : ((Scalar52.part2 (c5 + (limbs[6]'(by decide)) +
        Scalar52.product n2 (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[2]'(by decide))))).2 = r1
      have step6 : (Scalar52.part2 (c5 + (limbs[6]'(by decide)) + Scalar52.product n2
        (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[2]'(by decide)))) = (c6, r1) := Prod.ext carry6 digit6
      have h6 := part2_of_eq (c5 + (limbs[6]'(by decide)) + Scalar52.product n2
        (Scalar52.L.limbs[4]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[2]'(by decide))) c6 r1 input6 step6
      have input7 : c6 + (limbs[7]'(by decide)) + Scalar52.product n3
        (Scalar52.L.limbs[4]'(by decide)) < 2^112 := by
        exact row_input_bound1 a7 (Nat.lt_trans h6.2.1 (by decide : 2^60 < 2^61))
          p34.2
      generalize carry7 : ((Scalar52.part2 (c6 + (limbs[7]'(by decide)) +
        Scalar52.product n3 (Scalar52.L.limbs[4]'(by decide))))).1 = c7
      generalize digit7 : ((Scalar52.part2 (c6 + (limbs[7]'(by decide)) +
        Scalar52.product n3 (Scalar52.L.limbs[4]'(by decide))))).2 = r2
      have step7 : (Scalar52.part2 (c6 + (limbs[7]'(by decide)) + Scalar52.product n3
        (Scalar52.L.limbs[4]'(by decide)))) = (c7, r2) := Prod.ext carry7 digit7
      have h7 := part2_of_eq (c6 + (limbs[7]'(by decide)) + Scalar52.product n3
        (Scalar52.L.limbs[4]'(by decide))) c7 r2 input7 step7
      have input8 : c7 + (limbs[8]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[4]'(by decide)) < 2^112 := by
        exact row_input_bound1 a8 (Nat.lt_trans h7.2.1 (by decide : 2^60 < 2^61))
          p44.2
      generalize carry8 : ((Scalar52.part2 (c7 + (limbs[8]'(by decide)) +
        Scalar52.product n4 (Scalar52.L.limbs[4]'(by decide))))).1 = c8
      generalize digit8 : ((Scalar52.part2 (c7 + (limbs[8]'(by decide)) +
        Scalar52.product n4 (Scalar52.L.limbs[4]'(by decide))))).2 = r3
      have step8 : (Scalar52.part2 (c7 + (limbs[8]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[4]'(by decide)))) = (c8, r3) := Prod.ext carry8 digit8
      have h8 := part2_of_eq (c7 + (limbs[8]'(by decide)) + Scalar52.product n4
        (Scalar52.L.limbs[4]'(by decide))) c8 r3 input8 step8
      as_aux_lemma =>
        have lastWord : Scalar52.word c8 = c8 :=
          Nat.mod_eq_of_lt (Nat.lt_trans h8.2.1 (by decide : 2^60 < 2^64))
        let intermediate := Scalar52.ofLimbs r0 r1 r2 r3 c8
        have source : Scalar52.montgomery_reduce limbs = Scalar52.sub intermediate Scalar52.L := by
          as_aux_lemma =>
            dsimp only [intermediate]
            unfold Scalar52.montgomery_reduce
            rw [step0]
            dsimp only
            rw [step1]
            dsimp only
            rw [step2]
            dsimp only
            rw [step3]
            dsimp only
            rw [step4]
            dsimp only
            rw [step5]
            dsimp only
            rw [step6]
            dsimp only
            rw [step7]
            dsimp only
            rw [step8]
            dsimp only
            rw [lastWord]
        have identity := montgomery_rows_identity limbs c0 c1 c2 c3 c4 c5 c6 c7 c8
          n0 n1 n2 n3 n4 r0 r1 r2 r3 h0.1 h1.1 h2.1 h3.1 h4.1
          h0.2.2 h1.2.2 h2.2.2 h3.2.2 h4.2.2 h5.2.2 h6.2.2 h7.2.2 h8.2.2
        rw [source]
        exact montgomery_result_value (Scalar52_wide_as_Nat limbs) r0 r1 r2 r3 c8
          n0 n1 n2 n3 n4 h5.1 h6.1 h7.1 h8.1 h0.1 h1.1 h2.1 h3.1 h4.1 identity canonical


end Solanalib.Math.Curve25519Dalek
