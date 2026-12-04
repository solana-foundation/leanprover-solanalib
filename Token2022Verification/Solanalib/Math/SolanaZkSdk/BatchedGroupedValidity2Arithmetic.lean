import Solanalib.Math.Curve25519Dalek.RistrettoOperations
import Solanalib.Math.SolanaZkSdk.SigmaCommon
import Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2

/-!
# Direct arithmetic of the batched two-handle verifier

The actual variable-base Dalek multiplication and point addition implement the three
source affine combinations. Their correctness includes every identity and cancellation
case. The batching scalar is canonical because it uses the proved wide reduction.
-/

namespace Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2

open Curve25519Dalek Edwards
open Solanalib.Specs.Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2

attribute [local irreducible] RistrettoPoint.isIdentity

/-- Representation of the supplied keys and both ciphertexts, without identity guards. -/
structure StatementRep (statement : Statement)
    (Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup) : Prop where
  Pf : RistrettoRep statement.Pf Pf
  Ps : RistrettoRep statement.Ps Ps
  Clo : RistrettoRep statement.Clo Clo
  Chi : RistrettoRep statement.Chi Chi
  Dflo : RistrettoRep statement.Dflo Dflo
  Dfhi : RistrettoRep statement.Dfhi Dfhi
  Dslo : RistrettoRep statement.Dslo Dslo
  Dshi : RistrettoRep statement.Dshi Dshi

/-- Every actual batch challenge is a canonical source scalar, including the value zero. -/
theorem batch_challenge_wf (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : (batchChallenge transcript statement state).1.WF :=
  sigma_challenge_wf transcript (prepare transcript statement state) "t"

/-- The source combination of two raw points represents their affine group combination. -/
theorem batch_point_rep (lo hi : RistrettoPoint) (t : Scalar.Value)
    (glo ghi : RistrettoGroup) (hlo : RistrettoRep lo glo) (hhi : RistrettoRep hi ghi)
    (ht : t.WF) :
    RistrettoRep (lo.add (RistrettoPoint.scalarMul t hi)) (glo + scalarToField t • ghi) :=
  ristretto_add_rep hlo (ristretto_scalar_mul_rep t hhi ht)

/-- Every combined source point has the intended group value, even if that value is zero. -/
theorem combine_reps (statement : Statement) (t : Scalar.Value)
    (Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi) (ht : t.WF) :
    RistrettoRep (combine statement t).Pf Pf ∧
    RistrettoRep (combine statement t).Ps Ps ∧
    RistrettoRep (combine statement t).C (Clo + scalarToField t • Chi) ∧
    RistrettoRep (combine statement t).Df (Dflo + scalarToField t • Dfhi) ∧
    RistrettoRep (combine statement t).Ds (Dslo + scalarToField t • Dshi) := by
  exact ⟨rep.Pf, rep.Ps,
    batch_point_rep _ _ t _ _ rep.Clo rep.Chi ht,
    batch_point_rep _ _ t _ _ rep.Dflo rep.Dfhi ht,
    batch_point_rep _ _ t _ _ rep.Dslo rep.Dshi ht⟩

/-- These are exactly the three public guards; no combined commitment condition is added. -/
theorem public_guard_false_iff (statement : Statement) (Pf Clo Chi : RistrettoGroup)
    (hPf : RistrettoRep statement.Pf Pf) (hClo : RistrettoRep statement.Clo Clo)
    (hChi : RistrettoRep statement.Chi Chi) :
    publicIdentity statement = false ↔ Pf ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 := by
  have hf : statement.Pf.isIdentity = false ↔ Pf ≠ 0 := by
    rw [Bool.eq_false_iff]
    exact not_congr (ristretto_is_identity_iff hPf)
  have hlo : statement.Clo.isIdentity = false ↔ Clo ≠ 0 := by
    rw [Bool.eq_false_iff]
    exact not_congr (ristretto_is_identity_iff hClo)
  have hhi : statement.Chi.isIdentity = false ↔ Chi ≠ 0 := by
    rw [Bool.eq_false_iff]
    exact not_congr (ristretto_is_identity_iff hChi)
  rw [publicIdentity, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
  rw [hf, hlo, hhi]
  tauto

end Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2
