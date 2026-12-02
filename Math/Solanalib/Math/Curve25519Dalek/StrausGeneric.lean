import Solanalib.Math.Curve25519Dalek.Straus
import Solanalib.Specs.Curve25519Dalek.StrausGeneric

/-!
# Correctness of direct serial Straus multiplication for any input length

The proofs follow the actual ascending source column loop and descending 256-column loop.
Every coordinate update is justified by the existing coordinate and odd-multiple-table
proofs, and the source scalar recoding reconstructs the input integer. No multiscalar
multiplication correctness premise or call-site dispatch bound is needed.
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

private theorem column_prefix_rep {n : Nat} (nafs : Vector Scalar.Naf5 n)
    (points : Vector EdwardsPoint n) (P : Fin n → Point Ed25519)
    (hp : ∀ j : Fin n, ExtendedRep points[j.val] (P j))
    (hd : ∀ j : Fin n, Naf5Digits nafs[j.val]) (i : Fin 256)
    (t : CompletedPoint) (R : Point Ed25519) (ht : CompletedRep t R) :
    ∀ (count : Nat) (bounded : count ≤ n),
      CompletedRep
        (Straus.columnPrefixN nafs (points.map NafLookupTable5.ofPoint) i count bounded t)
        (R + ∑ j : Fin count,
          (nafs[j.val]'(Nat.lt_of_lt_of_le j.isLt bounded))[i.val] •
            P ⟨j.val, Nat.lt_of_lt_of_le j.isLt bounded⟩) := by
  intro count
  induction count with
  | zero =>
    intro bounded
    simpa only [Straus.columnPrefixN, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using ht
  | succ count ih =>
    intro bounded
    have previous := ih (Nat.le_trans (Nat.le_succ count) bounded)
    have result := add_digit_rep previous (hp ⟨count, by omega⟩)
      nafs[count][i.val] (hd ⟨count, by omega⟩ i)
    simpa only [Straus.columnPrefixN, Vector.getElem_map, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last, ← add_assoc] using result

private theorem column_rep {n : Nat} (nafs : Vector Scalar.Naf5 n)
    (points : Vector EdwardsPoint n) (P : Fin n → Point Ed25519)
    (hp : ∀ j : Fin n, ExtendedRep points[j.val] (P j))
    (hd : ∀ j : Fin n, Naf5Digits nafs[j.val]) (i : Fin 256)
    (t : CompletedPoint) (R : Point Ed25519) (ht : CompletedRep t R) :
    CompletedRep (Straus.columnN nafs (points.map NafLookupTable5.ofPoint) i t)
      (R + ∑ j : Fin n, nafs[j.val][i.val] • P j) := by
  simpa only [Straus.columnN] using column_prefix_rep nafs points P hp hd i t R ht n le_rfl

private theorem prefix_succ (digits : Scalar.Naf5) (count : Nat) (h : count < 256) :
    naf5Prefix digits (count + 1) = naf5Prefix digits count + digits[count] * (2 : Int)^count := by
  simp only [naf5Prefix, Finset.sum_range_succ, getElem!_pos digits count h]

private theorem prefix_full (digits : Scalar.Naf5) : naf5Prefix digits 256 = naf5Value digits := by
  unfold naf5Prefix naf5Value
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem!_pos digits i.val i.isLt]

private theorem loop_rep {n : Nat} (nafs : Vector Scalar.Naf5 n)
    (points : Vector EdwardsPoint n) (P : Fin n → Point Ed25519)
    (hp : ∀ j : Fin n, ExtendedRep points[j.val] (P j))
    (hd : ∀ j : Fin n, Naf5Digits nafs[j.val]) :
    ∀ (count : Nat) (bounded : count ≤ 256) (r : ProjectivePoint) (R : Point Ed25519),
      ProjectiveRep r R →
      ProjectiveRep (Straus.loopN nafs (points.map NafLookupTable5.ofPoint) count bounded r)
        ((2 : Int)^count • R + ∑ j : Fin n, naf5Prefix nafs[j.val] count • P j) := by
  intro count
  induction count with
  | zero =>
    intro _ r R hr
    simpa only [Straus.loopN, naf5Prefix, Finset.range_zero, Finset.sum_empty,
      pow_zero, one_smul, zero_smul, Finset.sum_const_zero, add_zero] using hr
  | succ count ih =>
    intro bounded r R hr
    have column := column_rep nafs points P hp hd
      ⟨count, by omega⟩ r.double (R + R) (projective_double_rep hr)
    have next := completed_as_projective_rep column
    have result := ih (by omega) _ _ next
    have equation :
        (2 : Int)^count • (R + R + ∑ j : Fin n, nafs[j.val][count] • P j) +
          ∑ j : Fin n, naf5Prefix nafs[j.val] count • P j =
        (2 : Int)^(count + 1) • R +
          ∑ j : Fin n, naf5Prefix nafs[j.val] (count + 1) • P j := by
      simp only [prefix_succ _ count (by omega), smul_add, Finset.smul_sum,
        add_smul, Finset.sum_add_distrib, ← mul_smul, pow_succ]
      simp only [mul_comm ((2 : Int)^count), mul_smul]
      module
    rw [equation] at result
    exact result

/-- The source recoding needs only a clear top bit, rather than canonical scalar bytes. -/
theorem straus_repN_of_lt_pow255 {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector EdwardsPoint n) (P : Fin n → Point Ed25519)
    (hp : ∀ j : Fin n, ExtendedRep points[j.val] (P j))
    (hs : ∀ j : Fin n, scalarBytesNat scalars[j.val] < 2^255) :
    ExtendedRep (Straus.vartimeMultiscalarMulN scalars points)
      (∑ j : Fin n, (scalarBytesNat scalars[j.val] : Int) • P j) := by
  have digits (j : Fin n) := scalar_naf5_digits scalars[j.val]
  have value (j : Fin n) := scalar_naf5_value scalars[j.val] (hs j)
  let nafs := scalars.map Scalar.non_adjacent_form5
  have result := projective_as_extended_rep
    (loop_rep nafs points P hp
      (by intro j; simpa only [nafs, Vector.getElem_map] using digits j)
      256 (by decide) ProjectivePoint.identity 0 projective_identity_rep)
  simpa only [Straus.vartimeMultiscalarMulN, prefix_full, nafs, Vector.getElem_map,
    value, smul_zero, zero_add] using result

/-- Canonical scalar representations suffice for the direct variable-time Straus law. -/
theorem straus_repN {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector EdwardsPoint n) (P : Fin n → Point Ed25519)
    (hp : ∀ j : Fin n, ExtendedRep points[j.val] (P j))
    (hs : ∀ j : Fin n, scalars[j.val].WF) :
    ExtendedRep (Straus.vartimeMultiscalarMulN scalars points)
      (∑ j : Fin n, (scalarBytesNat scalars[j.val] : Int) • P j) := by
  apply straus_repN_of_lt_pow255 scalars points P hp
  intro j
  exact lt_trans ((scalar_wf_iff_canonical _).mp (hs j)) (by decide : L < 2^255)

private theorem loop_three_eq (nafs : Vector Scalar.Naf5 3)
    (tables : Vector NafLookupTable5 3) (count : Nat) (bounded : count ≤ 256)
    (r : ProjectivePoint) :
    Straus.loopN nafs tables count bounded r = Straus.loop nafs tables count bounded r := by
  induction count generalizing r with
  | zero => rfl
  | succ count ih =>
    simpa only [Straus.loopN, Straus.loop, Straus.columnN,
      Straus.columnPrefixN, Straus.column] using ih (by omega)
      (Straus.columnN nafs tables ⟨count, by omega⟩ r.double).as_projective

/-- At length three, the generic loop returns exactly the existing implementation coordinates. -/
theorem straus_three_eq (scalars : Vector Scalar.Value 3) (points : Vector EdwardsPoint 3) :
    Straus.vartimeMultiscalarMulN scalars points = Straus.vartimeMultiscalarMul scalars points := by
  simp only [Straus.vartimeMultiscalarMulN, Straus.vartimeMultiscalarMul, loop_three_eq]

end Solanalib.Math.Curve25519Dalek
