import Solanalib.Math.Curve25519Dalek.LookupTable
import Solanalib.Math.Curve25519Dalek.ScalarRadix16
import Solanalib.Specs.Curve25519Dalek.ConstantTimeStraus

/-!
# Correctness of direct constant-time Straus

The actual source recoding, table scan and coordinate operations implement the scalar
weighted group sum. Representation premises concern only the raw source limbs and scalar
encoding: identities and zero scalars need no exclusions.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

/-- Four source projective doublings implement multiplication by sixteen. -/
theorem projective_double4_rep {a : ProjectivePoint} {P : Point Ed25519}
    (h : ProjectiveRep a P) : CompletedRep a.double4 ((16 : Int) • P) := by
  have first := projective_double_rep h
  have second := projective_double_rep (completed_as_projective_rep first)
  have third := projective_double_rep (completed_as_projective_rep second)
  have fourth := projective_double_rep (completed_as_projective_rep third)
  have value : ((P + P + (P + P)) + (P + P + (P + P))) +
      ((P + P + (P + P)) + (P + P + (P + P))) = (16 : Int) • P := by module
  simpa only [ProjectivePoint.double4, value] using fourth

/-- The source four-doubling extended-point wrapper has its documented group value. -/
theorem extended_mul_by_pow_2_4_rep {a : EdwardsPoint} {P : Point Ed25519}
    (h : ExtendedRep a P) : ExtendedRep a.mul_by_pow_2_4 ((16 : Int) • P) :=
  completed_as_extended_rep (projective_double4_rep (extended_as_projective_rep h))

/-- The integer represented by a prefix of the actual radix-sixteen digit array. -/
def radix16Prefix (digits : Scalar.Radix16) (count : Nat) : Int :=
  ∑ i ∈ Finset.range count, digits[i]! * (16 : Int)^i

/-- Appending a digit extends the represented integer by its radix-weighted value. -/
theorem radix16Prefix_succ (digits : Scalar.Radix16) (count : Nat) (h : count < 64) :
    radix16Prefix digits (count + 1) =
      radix16Prefix digits count + digits[count] * (16 : Int)^count := by
  simp only [radix16Prefix, Finset.sum_range_succ, getElem!_pos digits count h]

/-- The full prefix is the weighted integer value in the recoding theorem. -/
theorem radix16Prefix_full (digits : Scalar.Radix16) :
    radix16Prefix digits 64 = radix16Value digits := by
  unfold radix16Prefix radix16Value
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem!_pos digits i.val i.isLt]

private def columnPrefix {n : Nat} (digits : Vector Scalar.Radix16 n)
    (P : Vector (Point Ed25519) n) (j : Fin 64) (count : Nat) : Point Ed25519 :=
  ∑ i ∈ Finset.range count, (digits[i]!)[j.val] • P[i]!

private theorem columnPrefix_full {n : Nat} (digits : Vector Scalar.Radix16 n)
    (P : Vector (Point Ed25519) n) (j : Fin 64) :
    columnPrefix digits P j n = ∑ i : Fin n, digits[i][j.val] • P[i] := by
  unfold columnPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem!_pos digits i.val i.isLt, getElem!_pos P i.val i.isLt]
  rfl

private theorem ct_column_rep {n : Nat} (digits : Vector Scalar.Radix16 n)
    (points : Vector EdwardsPoint n) (P : Vector (Point Ed25519) n)
    (hp : ∀ i : Fin n, ExtendedRep points[i] P[i])
    (hd : ∀ i : Fin n, Radix16Digits digits[i]) (j : Fin 64) :
    ∀ (count : Nat) (bounded : count ≤ n) (q : EdwardsPoint) (Q : Point Ed25519),
      ExtendedRep q Q →
      ExtendedRep (ConstantTimeStraus.column digits (points.map LookupTable.ofPoint)
        j count bounded q) (Q + columnPrefix digits P j count) := by
  intro count
  induction count with
  | zero =>
    intro _ q Q hq
    simpa only [ConstantTimeStraus.column, columnPrefix, Finset.range_zero,
      Finset.sum_empty, add_zero] using hq
  | succ count ih =>
    intro bounded q Q hq
    have hc : count < n := by omega
    have selected := lookup_table_select_rep (hp ⟨count, hc⟩) digits[count][j.val]
      (hd ⟨count, hc⟩ j).1 (hd ⟨count, hc⟩ j).2
    have result := completed_as_extended_rep
      (extended_add_niels_rep (ih (by omega) q Q hq) selected)
    simpa only [ConstantTimeStraus.column, Vector.getElem_map, Fin.getElem_fin, columnPrefix,
      Finset.sum_range_succ, getElem!_pos digits count hc, getElem!_pos P count hc,
      add_assoc] using result

private theorem ct_loop_rep {n : Nat} (digits : Vector Scalar.Radix16 n)
    (points : Vector EdwardsPoint n) (P : Vector (Point Ed25519) n)
    (hp : ∀ i : Fin n, ExtendedRep points[i] P[i])
    (hd : ∀ i : Fin n, Radix16Digits digits[i]) :
    ∀ (count : Nat) (bounded : count ≤ 64) (q : EdwardsPoint) (Q : Point Ed25519),
      ExtendedRep q Q →
      ExtendedRep (ConstantTimeStraus.loop digits (points.map LookupTable.ofPoint)
        count bounded q)
        ((16 : Int)^count • Q + ∑ i : Fin n, radix16Prefix digits[i] count • P[i]) := by
  intro count
  induction count with
  | zero =>
    intro _ q Q hq
    simpa only [ConstantTimeStraus.loop, radix16Prefix, Finset.range_zero,
      Finset.sum_empty, pow_zero, one_smul, zero_smul, Finset.sum_const_zero,
      add_zero] using hq
  | succ count ih =>
    intro bounded q Q hq
    have step := ct_column_rep digits points P hp hd ⟨count, by omega⟩ n (by omega)
      q.mul_by_pow_2_4 ((16 : Int) • Q) (extended_mul_by_pow_2_4_rep hq)
    rw [columnPrefix_full] at step
    have result := ih (by omega) _ _ step
    have equation :
        (16 : Int)^count • ((16 : Int) • Q +
          ∑ i : Fin n, digits[i][count] • P[i]) +
            ∑ i : Fin n, radix16Prefix digits[i] count • P[i] =
        (16 : Int)^(count + 1) • Q +
          ∑ i : Fin n, radix16Prefix digits[i] (count + 1) • P[i] := by
      simp only [smul_add, Finset.smul_sum, pow_succ, mul_smul]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [radix16Prefix_succ _ _ (by omega)]
      module
    rw [equation] at result
    exact result

/-- The concrete source loop needs only the scalar high-bit invariant used by recoding. -/
theorem ct_straus_rep_of_bounded {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector EdwardsPoint n) (P : Vector (Point Ed25519) n)
    (hp : ∀ i : Fin n, ExtendedRep points[i] P[i])
    (hs : ∀ i : Fin n, scalarBytesNat scalars[i] < 2^255) :
    ExtendedRep (ConstantTimeStraus.multiscalarMulN scalars points)
      (∑ i : Fin n, (scalarBytesNat scalars[i] : Int) • P[i]) := by
  let digits := scalars.map Scalar.as_radix_16
  have hd : ∀ i : Fin n, Radix16Digits digits[i] := by
    intro i
    simp only [digits, Fin.getElem_fin, Vector.getElem_map]
    exact (scalar_radix16_value scalars[i.val] (hs i)).1
  have result := ct_loop_rep digits points P hp hd 64 (by decide)
    EdwardsPoint.identity 0 extended_identity_rep
  simp only [smul_zero, zero_add, radix16Prefix_full, digits,
    Fin.getElem_fin, Vector.getElem_map] at result
  have values : (∑ i : Fin n, radix16Value (Scalar.as_radix_16 scalars[i.val]) • P[i.val]) =
      ∑ i : Fin n, (scalarBytesNat scalars[i.val] : Int) • P[i.val] := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(scalar_radix16_value scalars[i.val] (by simpa only [Fin.getElem_fin] using hs i)).2]
  rw [values] at result
  simpa only [ConstantTimeStraus.multiscalarMulN, Fin.getElem_fin] using result

/-- Canonical scalar inputs satisfy the constant-time source multiscalar law. -/
theorem ct_straus_rep {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector EdwardsPoint n) (P : Vector (Point Ed25519) n)
    (hp : ∀ i : Fin n, ExtendedRep points[i] P[i])
    (hs : ∀ i : Fin n, scalars[i].WF) :
    ExtendedRep (ConstantTimeStraus.multiscalarMulN scalars points)
      (∑ i : Fin n, (scalarBytesNat scalars[i] : Int) • P[i]) := by
  apply ct_straus_rep_of_bounded scalars points P hp
  intro i
  exact lt_trans ((scalar_wf_iff_canonical scalars[i]).mp (hs i)) (by decide : L < 2^255)

end Solanalib.Math.Curve25519Dalek
