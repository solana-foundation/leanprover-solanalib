import Solanalib.Math.Curve25519Dalek.RistrettoBridge
import Solanalib.Math.Curve25519Dalek.StrausGeneric
import Solanalib.Specs.Curve25519Dalek.RistrettoMsm

/-!
# Direct Ristretto variable-time multiscalar multiplication correctness

The concrete serial Straus loop is mapped into the existing Ristretto quotient group.
Canonical scalar representations and valid point representations suffice; no identity,
nonzero-point, independence or backend-dispatch premise is used by this arithmetic result.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

/-- A clear top bit suffices for the actual Ristretto source variable-time multiplication. -/
theorem ristretto_msm_repN_of_lt_pow255 {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector RistrettoPoint n) (g : Fin n → RistrettoGroup)
    (hp : ∀ j : Fin n, RistrettoRep points[j.val] (g j))
    (hs : ∀ j : Fin n, scalarBytesNat scalars[j.val] < 2^255) :
    RistrettoRep (RistrettoPoint.vartimeMultiscalarMulN scalars points)
      (∑ j : Fin n, scalarToField scalars[j.val] • g j) := by
  classical
  choose P rep quotient using hp
  have raw := straus_repN_of_lt_pow255 scalars (points.map RistrettoPoint.point)
    (fun j => (P j).val) (by intro j; simpa only [Vector.getElem_map] using rep j) hs
  let result : twoE := ∑ j : Fin n, (scalarBytesNat scalars[j.val] : Int) • P j
  refine ⟨result, ?_, ?_⟩
  · change ExtendedRep
      (Straus.vartimeMultiscalarMulN scalars (points.map RistrettoPoint.point))
      (twoE.subtype result)
    simpa only [result, map_sum, map_zsmul, AddSubgroup.subtype_apply] using raw
  · simp only [result, mk, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← quotient j]
    simp only [mk, scalarToField, Nat.cast_smul_eq_nsmul]

/-- The direct Ristretto wrapper represents the scalar-field sum for every input length. -/
theorem ristretto_msm_repN {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector RistrettoPoint n) (g : Fin n → RistrettoGroup)
    (hp : ∀ j : Fin n, RistrettoRep points[j.val] (g j))
    (hs : ∀ j : Fin n, scalars[j.val].WF) :
    RistrettoRep (RistrettoPoint.vartimeMultiscalarMulN scalars points)
      (∑ j : Fin n, scalarToField scalars[j.val] • g j) := by
  apply ristretto_msm_repN_of_lt_pow255 scalars points g hp
  intro j
  exact lt_trans ((scalar_wf_iff_canonical _).mp (hs j)) (by decide : L < 2^255)

/-- The generic three-term Ristretto call agrees exactly with the existing direct call. -/
theorem ristretto_msm_three_eq (scalars : Vector Scalar.Value 3)
    (points : Vector RistrettoPoint 3) :
    RistrettoPoint.vartimeMultiscalarMulN scalars points =
      RistrettoPoint.vartimeMultiscalarMul scalars points := by
  unfold RistrettoPoint.vartimeMultiscalarMulN RistrettoPoint.vartimeMultiscalarMul
  rw [straus_three_eq]

end Solanalib.Math.Curve25519Dalek
