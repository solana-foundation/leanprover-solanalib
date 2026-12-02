import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Solanalib.Math.Curve25519Dalek.Basic

/-!
# Vandermonde coefficient recovery

The folded check is a polynomial `∑ᵢ wⁱ • Rᵢ` with module-valued residual coefficients.
Vanishing at `k` distinct evaluation points forces every coefficient of a degree-`< k`
polynomial to be zero. The theorems take the evaluations and their distinctness as premises.
They do not require any evaluation point to be nonzero. Availability of the corresponding
accepting run family retains its cryptographic boundary.

The proofs reuse the existing coefficient-recovery arguments.
The coefficient module remains arbitrary over the actual Dalek scalar field, so the results
apply both to scalar coefficients and to Ristretto-valued verifier residuals.
-/

namespace Solanalib.Math.SolanaZkSdk

open Curve25519Dalek

variable {V : Type*} [AddCommGroup V] [Module (ZMod L) V]

/-- A polynomial with `k` module-valued coefficients that vanishes at `k` distinct scalar
values has every coefficient zero. The values may include zero. -/
theorem vandermonde_coeffs_zero {k : Nat} (w : Fin k → ZMod L) (R : Fin k → V)
    (hw : Function.Injective w)
    (hvanish : ∀ j : Fin k, ∑ i : Fin k, (w j)^(i : Nat) • R i = 0) :
    ∀ i, R i = 0 := by
  set Vm : Matrix (Fin k) (Fin k) (ZMod L) := Matrix.vandermonde w with hV
  have hdet : Vm.det ≠ 0 := by
    rw [hV, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr
      (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j hj => ?_))
    exact sub_ne_zero.mpr (hw.ne (Finset.mem_Ioi.mp hj).ne')
  have hMV : Vm⁻¹ * Vm = 1 := Matrix.nonsing_inv_mul Vm (isUnit_iff_ne_zero.mpr hdet)
  have hrow : ∀ j : Fin k, (∑ i : Fin k, Vm j i • R i) = 0 := by
    intro j
    have hvv : (∑ i : Fin k, Vm j i • R i) = ∑ i : Fin k, (w j)^(i : Nat) • R i := by
      rw [hV]
      simp only [Matrix.vandermonde_apply]
    rw [hvv]
    exact hvanish j
  intro i0
  have hsum0 : (∑ i : Fin k, (Vm⁻¹ * Vm) i0 i • R i) = 0 := by
    calc
      ∑ i : Fin k, (Vm⁻¹ * Vm) i0 i • R i =
          ∑ i : Fin k, (∑ j, Vm⁻¹ i0 j * Vm j i) • R i := by
        simp only [Matrix.mul_apply]
      _ = ∑ i : Fin k, ∑ j, (Vm⁻¹ i0 j * Vm j i) • R i := by
        simp only [Finset.sum_smul]
      _ = ∑ j, ∑ i : Fin k, (Vm⁻¹ i0 j * Vm j i) • R i := Finset.sum_comm
      _ = ∑ j, Vm⁻¹ i0 j • ∑ i : Fin k, Vm j i • R i := by
        simp only [mul_smul, ← Finset.smul_sum]
      _ = 0 := by simp only [hrow, smul_zero, Finset.sum_const_zero]
  have hid : (∑ i : Fin k, (Vm⁻¹ * Vm) i0 i • R i) = R i0 := by
    rw [hMV]
    simp [Matrix.one_apply]
  rw [← hid]
  exact hsum0

/-- Two distinct weights recover both coefficients of a degree-one folded check. -/
theorem vandermonde2 {R0 R1 : V} {w1 w2 : ZMod L} (h12 : w1 ≠ w2)
    (e1 : R0 + w1 • R1 = 0) (e2 : R0 + w2 • R1 = 0) :
    R0 = 0 ∧ R1 = 0 := by
  have hw : Function.Injective ![w1, w2] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hvanish : ∀ j : Fin 2, ∑ i : Fin 2, (![w1, w2] j)^(i : Nat) • ![R0, R1] i = 0 := by
    intro j
    fin_cases j
    · simpa [Fin.sum_univ_two] using e1
    · simpa [Fin.sum_univ_two] using e2
  have key := vandermonde_coeffs_zero ![w1, w2] ![R0, R1] hw hvanish
  exact ⟨by simpa using key 0, by simpa using key 1⟩

/-- Three distinct weights recover all coefficients of a degree-two folded check. -/
theorem vandermonde3 {R0 R1 R2 : V} {w1 w2 w3 : ZMod L}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (e1 : R0 + w1 • R1 + (w1 * w1) • R2 = 0)
    (e2 : R0 + w2 • R1 + (w2 * w2) • R2 = 0)
    (e3 : R0 + w3 • R1 + (w3 * w3) • R2 = 0) :
    R0 = 0 ∧ R1 = 0 ∧ R2 = 0 := by
  have hw : Function.Injective ![w1, w2, w3] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hvanish : ∀ j : Fin 3,
      ∑ i : Fin 3, (![w1, w2, w3] j)^(i : Nat) • ![R0, R1, R2] i = 0 := by
    intro j
    fin_cases j
    · simpa [Fin.sum_univ_three, pow_two] using e1
    · simpa [Fin.sum_univ_three, pow_two] using e2
    · simpa [Fin.sum_univ_three, pow_two] using e3
  have key := vandermonde_coeffs_zero ![w1, w2, w3] ![R0, R1, R2] hw hvanish
  exact ⟨by simpa using key 0, by simpa using key 1, by simpa using key 2⟩

/-- Four distinct weights recover all coefficients of a degree-three folded check. -/
theorem vandermonde4 {R0 R1 R2 R3 : V} {w1 w2 w3 w4 : ZMod L}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4)
    (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (e1 : R0 + w1 • R1 + (w1 * w1) • R2 + (w1 * w1 * w1) • R3 = 0)
    (e2 : R0 + w2 • R1 + (w2 * w2) • R2 + (w2 * w2 * w2) • R3 = 0)
    (e3 : R0 + w3 • R1 + (w3 * w3) • R2 + (w3 * w3 * w3) • R3 = 0)
    (e4 : R0 + w4 • R1 + (w4 * w4) • R2 + (w4 * w4 * w4) • R3 = 0) :
    R0 = 0 ∧ R1 = 0 ∧ R2 = 0 ∧ R3 = 0 := by
  have hw : Function.Injective ![w1, w2, w3, w4] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hvanish : ∀ j : Fin 4,
      ∑ i : Fin 4, (![w1, w2, w3, w4] j)^(i : Nat) • ![R0, R1, R2, R3] i = 0 := by
    intro j
    fin_cases j
    · simpa [Fin.sum_univ_four, pow_succ, pow_zero, one_mul] using e1
    · simpa [Fin.sum_univ_four, pow_succ, pow_zero, one_mul] using e2
    · simpa [Fin.sum_univ_four, pow_succ, pow_zero, one_mul] using e3
    · simpa [Fin.sum_univ_four, pow_succ, pow_zero, one_mul] using e4
  have key := vandermonde_coeffs_zero ![w1, w2, w3, w4] ![R0, R1, R2, R3] hw hvanish
  exact ⟨by simpa using key 0, by simpa using key 1, by simpa using key 2, by simpa using key 3⟩

end Solanalib.Math.SolanaZkSdk
