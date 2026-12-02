import Solanalib.Math.Curve25519Dalek.RistrettoOperations
import Solanalib.Math.SolanaZkSdk.SigmaCommon
import Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3

/-!
# Direct arithmetic of the batched three-handle verifier

The direct Dalek addition and radix-sixteen scalar multiplication implement every
source combination. All component handles and the combined commitment may be zero.
The canonicality of the batching challenge follows from its actual 64-byte reduction.
-/

namespace Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3

open Curve25519Dalek Edwards
open Solanalib.Specs.Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3

attribute [local irreducible] RistrettoPoint.isIdentity

/-- Representation obligations for the supplied keys and both source ciphertexts. -/
structure StatementRep (statement : Statement)
    (Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup) : Prop where
  Pf : RistrettoRep statement.Pf Pf
  Ps : RistrettoRep statement.Ps Ps
  Pt : RistrettoRep statement.Pt Pt
  Clo : RistrettoRep statement.Clo Clo
  Chi : RistrettoRep statement.Chi Chi
  Dflo : RistrettoRep statement.Dflo Dflo
  Dfhi : RistrettoRep statement.Dfhi Dfhi
  Dslo : RistrettoRep statement.Dslo Dslo
  Dshi : RistrettoRep statement.Dshi Dshi
  Dtlo : RistrettoRep statement.Dtlo Dtlo
  Dthi : RistrettoRep statement.Dthi Dthi

/-- The actual wide reduction supplies a canonical batching scalar, including zero. -/
theorem batch_challenge_wf (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : (batchChallenge transcript statement state).1.WF :=
  sigma_challenge_wf transcript (prepare transcript statement state) "t"

/-- Source batching on a single point pair includes every identity and cancellation case. -/
theorem batch_point_rep (lo hi : RistrettoPoint) (t : Scalar.Value)
    (glo ghi : RistrettoGroup) (hlo : RistrettoRep lo glo) (hhi : RistrettoRep hi ghi)
    (ht : t.WF) :
    RistrettoRep (lo.add (RistrettoPoint.scalarMul t hi)) (glo + scalarToField t • ghi) :=
  ristretto_add_rep hlo (ristretto_scalar_mul_rep t hhi ht)

/-- Every raw combined point denotes its affine combination at the actual scalar value. -/
theorem combine_reps (statement : Statement) (t : Scalar.Value)
    (Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (ht : t.WF) :
    RistrettoRep (combine statement t).Pf Pf ∧
    RistrettoRep (combine statement t).Ps Ps ∧
    RistrettoRep (combine statement t).Pt Pt ∧
    RistrettoRep (combine statement t).C (Clo + scalarToField t • Chi) ∧
    RistrettoRep (combine statement t).Df (Dflo + scalarToField t • Dfhi) ∧
    RistrettoRep (combine statement t).Ds (Dslo + scalarToField t • Dshi) ∧
    RistrettoRep (combine statement t).Dt (Dtlo + scalarToField t • Dthi) := by
  exact ⟨rep.Pf, rep.Ps, rep.Pt,
    batch_point_rep _ _ t _ _ rep.Clo rep.Chi ht,
    batch_point_rep _ _ t _ _ rep.Dflo rep.Dfhi ht,
    batch_point_rep _ _ t _ _ rep.Dslo rep.Dshi ht,
    batch_point_rep _ _ t _ _ rep.Dtlo rep.Dthi ht⟩

/-- The public wrapper guard has precisely four semantic conditions.
Neither the optional key nor any combined point acquires an extra nonzero premise. -/
theorem public_guard_false_iff (statement : Statement)
    (Pf Ps Clo Chi : RistrettoGroup)
    (hPf : RistrettoRep statement.Pf Pf) (hPs : RistrettoRep statement.Ps Ps)
    (hClo : RistrettoRep statement.Clo Clo) (hChi : RistrettoRep statement.Chi Chi) :
    publicGuard statement = false ↔ Pf ≠ 0 ∧ Ps ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 := by
  simp only [publicGuard, Bool.or_eq_false_iff]
  simp only [Bool.eq_false_iff, ne_eq,
    ristretto_is_identity_iff hPf, ristretto_is_identity_iff hPs,
    ristretto_is_identity_iff hClo, ristretto_is_identity_iff hChi]
  tauto

end Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3
