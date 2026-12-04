import Solanalib.Math.Curve25519Dalek.NafLookupTable
import Solanalib.Math.Curve25519Dalek.ScalarNaf
import Solanalib.Specs.Curve25519Dalek.Straus

/-!
# Direct serial Straus correctness

Each loop iteration uses the proved source doubling, cached addition/subtraction and actual
odd-multiple lookup table. The descending-column invariant is the usual weighted digit sum.
Scalar recoding reconstructs the input integer, so no MSM correctness assumption is needed.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

private theorem add_digit_rep {t : CompletedPoint} {a : EdwardsPoint}
    {R P : Point Ed25519} (ht : CompletedRep t R) (ha : ExtendedRep a P)
    (digit : Int) (valid : digit = 0 ∨ (digit.natAbs < 16 ∧ Odd digit)) :
    CompletedRep (Straus.addDigit t (NafLookupTable5.ofPoint a) digit) (R + digit • P) := by
  unfold Straus.addDigit
  split
  · rename_i positive
    have hd := valid.resolve_left (by omega)
    have odd : digit.toNat % 2 = 1 := by have := Int.odd_iff.mp hd.2; omega
    have table := naf_table_select_rep ha digit.toNat (by omega) odd
    have result := extended_add_niels_rep (completed_as_extended_rep ht) table
    have cast : (digit.toNat : Int) = digit := by omega
    simpa only [← natCast_zsmul, cast] using result
  · rename_i nonpositive
    split
    · rename_i negative
      have hd := valid.resolve_left (by omega)
      have odd : (-digit).toNat % 2 = 1 := by have := Int.odd_iff.mp hd.2; omega
      have table := naf_table_select_rep ha (-digit).toNat (by omega) odd
      have result := extended_sub_niels_rep (completed_as_extended_rep ht) table
      have cast : ((-digit).toNat : Int) = -digit := by omega
      simpa only [← natCast_zsmul, cast, neg_smul, sub_neg_eq_add] using result
    · have zero : digit = 0 := by omega
      simpa only [zero, zero_smul, add_zero] using ht

private theorem column_rep (nafs : Vector Scalar.Naf5 3) (points : Vector EdwardsPoint 3)
    (P₀ P₁ P₂ : Point Ed25519)
    (h₀ : ExtendedRep points[0] P₀) (h₁ : ExtendedRep points[1] P₁)
    (h₂ : ExtendedRep points[2] P₂)
    (d₀ : Naf5Digits nafs[0]) (d₁ : Naf5Digits nafs[1]) (d₂ : Naf5Digits nafs[2])
    (i : Fin 256) (t : CompletedPoint) (R : Point Ed25519) (ht : CompletedRep t R) :
    CompletedRep (Straus.column nafs (points.map NafLookupTable5.ofPoint) i t)
      (R + nafs[0][i.val] • P₀ + nafs[1][i.val] • P₁ + nafs[2][i.val] • P₂) := by
  have first := add_digit_rep ht h₀ nafs[0][i.val] (d₀ i)
  have second := add_digit_rep first h₁ nafs[1][i.val] (d₁ i)
  have third := add_digit_rep second h₂ nafs[2][i.val] (d₂ i)
  simpa only [Straus.column, Vector.getElem_map] using third

/-- The integer represented by a finite prefix of a source NAF array. -/
def naf5Prefix (digits : Scalar.Naf5) (count : Nat) : Int :=
  ∑ i ∈ Finset.range count, digits[i]! * (2 : Int)^i

private theorem prefix_succ (digits : Scalar.Naf5) (count : Nat) (h : count < 256) :
    naf5Prefix digits (count + 1) = naf5Prefix digits count + digits[count] * (2 : Int)^count := by
  simp only [naf5Prefix, Finset.sum_range_succ, getElem!_pos digits count h]

private theorem prefix_full (digits : Scalar.Naf5) : naf5Prefix digits 256 = naf5Value digits := by
  unfold naf5Prefix naf5Value
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem!_pos digits i.val i.isLt]

private theorem loop_rep (nafs : Vector Scalar.Naf5 3) (points : Vector EdwardsPoint 3)
    (P₀ P₁ P₂ : Point Ed25519)
    (h₀ : ExtendedRep points[0] P₀) (h₁ : ExtendedRep points[1] P₁)
    (h₂ : ExtendedRep points[2] P₂)
    (d₀ : Naf5Digits nafs[0]) (d₁ : Naf5Digits nafs[1]) (d₂ : Naf5Digits nafs[2]) :
    ∀ (count : Nat) (bounded : count ≤ 256) (r : ProjectivePoint) (R : Point Ed25519),
      ProjectiveRep r R →
      ProjectiveRep (Straus.loop nafs (points.map NafLookupTable5.ofPoint) count bounded r)
        ((2 : Int)^count • R + naf5Prefix nafs[0] count • P₀ +
          naf5Prefix nafs[1] count • P₁ + naf5Prefix nafs[2] count • P₂) := by
  intro count
  induction count with
  | zero =>
    intro _ r R hr
    simpa only [Straus.loop, naf5Prefix, Finset.range_zero, Finset.sum_empty,
      pow_zero, one_smul, zero_smul, add_zero] using hr
  | succ count ih =>
    intro bounded r R hr
    have column := column_rep nafs points P₀ P₁ P₂ h₀ h₁ h₂ d₀ d₁ d₂
      ⟨count, by omega⟩ r.double (R + R) (projective_double_rep hr)
    have next := completed_as_projective_rep column
    have result := ih (by omega) _ _ next
    have equation :
        (2 : Int)^count • (R + R + nafs[0][count] • P₀ +
          nafs[1][count] • P₁ + nafs[2][count] • P₂) +
          naf5Prefix nafs[0] count • P₀ + naf5Prefix nafs[1] count • P₁ +
          naf5Prefix nafs[2] count • P₂ =
        (2 : Int)^(count + 1) • R + naf5Prefix nafs[0] (count + 1) • P₀ +
          naf5Prefix nafs[1] (count + 1) • P₁ + naf5Prefix nafs[2] (count + 1) • P₂ := by
      rw [prefix_succ _ _ (by omega), prefix_succ _ _ (by omega),
        prefix_succ _ _ (by omega), pow_succ]
      module
    rw [equation] at result
    exact result

/-- The concrete source three-term Straus loop returns the integer-weighted Edwards sum. -/
theorem straus_rep (scalars : Vector Scalar.Value 3) (points : Vector EdwardsPoint 3)
    (P₀ P₁ P₂ : Point Ed25519)
    (h₀ : ExtendedRep points[0] P₀) (h₁ : ExtendedRep points[1] P₁)
    (h₂ : ExtendedRep points[2] P₂)
    (s₀ : scalars[0].WF) (s₁ : scalars[1].WF) (s₂ : scalars[2].WF) :
    ExtendedRep (Straus.vartimeMultiscalarMul scalars points)
      ((scalarBytesNat scalars[0] : Int) • P₀ +
        (scalarBytesNat scalars[1] : Int) • P₁ + (scalarBytesNat scalars[2] : Int) • P₂) := by
  have d₀ := scalar_naf5_of_wf scalars[0] s₀
  have d₁ := scalar_naf5_of_wf scalars[1] s₁
  have d₂ := scalar_naf5_of_wf scalars[2] s₂
  let nafs := scalars.map Scalar.non_adjacent_form5
  have result := projective_as_extended_rep
    (loop_rep nafs points P₀ P₁ P₂ h₀ h₁ h₂
      (by simpa only [nafs, Vector.getElem_map] using d₀.1)
      (by simpa only [nafs, Vector.getElem_map] using d₁.1)
      (by simpa only [nafs, Vector.getElem_map] using d₂.1)
      256 (by decide) ProjectivePoint.identity 0 projective_identity_rep)
  simpa only [Straus.vartimeMultiscalarMul, prefix_full, nafs, Vector.getElem_map,
    d₀.2, d₁.2, d₂.2, smul_zero, zero_add] using result

end Solanalib.Math.Curve25519Dalek
