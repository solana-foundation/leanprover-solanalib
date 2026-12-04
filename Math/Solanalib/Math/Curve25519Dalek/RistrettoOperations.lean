import Solanalib.Math.Curve25519Dalek.RistrettoBridge
import Solanalib.Math.Curve25519Dalek.VariableBase
import Solanalib.Specs.Curve25519Dalek.RistrettoOperations

/-!
# Correctness of direct Ristretto operations

The direct source operations preserve the existing Ristretto quotient representation.
Scalar multiplication and constant-time multiscalar multiplication use their respective
proved radix-sixteen routines. These laws include zero scalars and identity points.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

attribute [local irreducible] ConstantTimeStraus.multiscalarMulN VariableBase.mul

/-- Source extended addition represents the Edwards group operation. -/
theorem extended_add_rep {a b : EdwardsPoint} {P Q : Point Ed25519}
    (ha : ExtendedRep a P) (hb : ExtendedRep b Q) : ExtendedRep (a.add b) (P + Q) :=
  completed_as_extended_rep (extended_add_niels_rep ha (extended_as_niels_rep hb))

/-- Source extended subtraction represents Edwards group subtraction. -/
theorem extended_sub_rep {a b : EdwardsPoint} {P Q : Point Ed25519}
    (ha : ExtendedRep a P) (hb : ExtendedRep b Q) : ExtendedRep (a.sub b) (P - Q) :=
  completed_as_extended_rep (extended_sub_niels_rep ha (extended_as_niels_rep hb))

/-- The raw source Ristretto identity represents zero in the quotient. -/
theorem ristretto_identity_rep : RistrettoRep RistrettoPoint.identity 0 :=
  ⟨0, extended_identity_rep, rfl⟩

/-- The actual source addition implements addition in the existing Ristretto group. -/
theorem ristretto_add_rep {a b : RistrettoPoint} {g h : RistrettoGroup}
    (ha : RistrettoRep a g) (hb : RistrettoRep b h) :
    RistrettoRep (a.add b) (g + h) := by
  obtain ⟨P, hp, rfl⟩ := ha
  obtain ⟨Q, hq, rfl⟩ := hb
  refine ⟨P + Q, ?_, rfl⟩
  simpa only [RistrettoPoint.add, AddSubgroup.coe_add] using extended_add_rep hp hq

/-- The actual source subtraction implements subtraction in the Ristretto group. -/
theorem ristretto_sub_rep {a b : RistrettoPoint} {g h : RistrettoGroup}
    (ha : RistrettoRep a g) (hb : RistrettoRep b h) :
    RistrettoRep (a.sub b) (g - h) := by
  obtain ⟨P, hp, rfl⟩ := ha
  obtain ⟨Q, hq, rfl⟩ := hb
  refine ⟨P - Q, ?_, rfl⟩
  simpa only [RistrettoPoint.sub, AddSubgroup.coe_sub] using extended_sub_rep hp hq

/-- Source variable-base multiplication, under precisely the source high-bit invariant. -/
theorem ristretto_scalar_mul_rep_of_bounded (scalar : Scalar.Value) {point : RistrettoPoint}
    {g : RistrettoGroup} (hp : RistrettoRep point g)
    (hs : scalarBytesNat scalar < 2^255) :
    RistrettoRep (RistrettoPoint.scalarMul scalar point) (scalarToField scalar • g) := by
  obtain ⟨P, rep, rfl⟩ := hp
  refine ⟨(scalarBytesNat scalar : Int) • P, ?_, ?_⟩
  · simpa only [RistrettoPoint.scalarMul, AddSubgroup.coe_zsmul] using
      variable_base_rep_of_bounded point.point scalar P.val rep hs
  · simp only [mk, scalarToField, Nat.cast_smul_eq_nsmul, QuotientAddGroup.mk_nsmul]

/-- Canonical scalar inputs satisfy the direct variable-base multiplication law. -/
theorem ristretto_scalar_mul_rep (scalar : Scalar.Value) {point : RistrettoPoint}
    {g : RistrettoGroup} (hp : RistrettoRep point g) (hs : scalar.WF) :
    RistrettoRep (RistrettoPoint.scalarMul scalar point) (scalarToField scalar • g) := by
  apply ristretto_scalar_mul_rep_of_bounded scalar hp
  exact lt_trans ((scalar_wf_iff_canonical scalar).mp hs) (by decide : L < 2^255)

/-- The direct source MSM law needs only the source high-bit invariant of each scalar. -/
theorem ristretto_ct_msm_rep_of_bounded {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector RistrettoPoint n) (g : Vector RistrettoGroup n)
    (hp : ∀ i : Fin n, RistrettoRep points[i] g[i])
    (hs : ∀ i : Fin n, scalarBytesNat scalars[i] < 2^255) :
    RistrettoRep (RistrettoPoint.multiscalarMulN scalars points)
      (∑ i : Fin n, scalarToField scalars[i] • g[i]) := by
  classical
  choose P rep eq using hp
  let rawPoints := Vector.ofFn (fun i : Fin n => (P i).val)
  have raw := ct_straus_rep_of_bounded scalars (points.map RistrettoPoint.point) rawPoints
    (fun i => by
      simp only [Fin.getElem_fin, Vector.getElem_map, rawPoints, Vector.getElem_ofFn]
      exact rep i) hs
  refine ⟨∑ i : Fin n, (scalarBytesNat scalars[i] : Int) • P i, ?_, ?_⟩
  · change ExtendedRep _ (twoE.subtype (∑ i : Fin n, (scalarBytesNat scalars[i] : Int) • P i))
    rw [map_sum]
    simpa only [RistrettoPoint.multiscalarMulN, rawPoints, Fin.getElem_fin, Vector.getElem_ofFn,
      AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul] using raw
  · simp only [mk, QuotientAddGroup.mk_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← eq i]
    simp only [mk, scalarToField, Nat.cast_smul_eq_nsmul, QuotientAddGroup.mk_nsmul]

/-- The actual source constant-time MSM represents the scalar-field linear combination. -/
theorem ristretto_ct_msm_rep {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector RistrettoPoint n) (g : Vector RistrettoGroup n)
    (hp : ∀ i : Fin n, RistrettoRep points[i] g[i])
    (hs : ∀ i : Fin n, scalars[i].WF) :
    RistrettoRep (RistrettoPoint.multiscalarMulN scalars points)
      (∑ i : Fin n, scalarToField scalars[i] • g[i]) := by
  apply ristretto_ct_msm_rep_of_bounded scalars points g hp
  intro i
  exact lt_trans ((scalar_wf_iff_canonical scalars[i]).mp (hs i)) (by decide : L < 2^255)

end Solanalib.Math.Curve25519Dalek
