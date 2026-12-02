import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.Curve25519Dalek.RistrettoMsm
import Solanalib.Math.Curve25519Dalek.ScalarOperations
import Solanalib.Math.SolanaZkSdk.Vandermonde
import Solanalib.Specs.SolanaZkSdk.CiphertextCommitmentEquality

/-!
# Ciphertext–commitment equality: direct verifier equations

The algebraic witness, documented equations and folding argument reuse the existing
ciphertext-equality mathematics.
The implementation correspondence proves the actual Dalek scalar, decoding,
identity and eleven-term serial Straus operations.

Algebraic completeness covers every nonce. Actual acceptance still depends on the
implemented identity checks; the separate honest-data classification exposes those cases.
-/

namespace Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek
open CiphertextCommitmentEqualityProof

attribute [local irreducible] Scalar.mul Scalar.neg Scalar.ONE scalarToField

/-- Mathematical interpretations of the supplied generators and four public points. -/
structure Parameters where
  G : Edwards.RistrettoGroup
  H : Edwards.RistrettoGroup
  P : Edwards.RistrettoGroup
  Cct : Edwards.RistrettoGroup
  D : Edwards.RistrettoGroup
  Ccomm : Edwards.RistrettoGroup

/-- Representation obligations only: every point, including identity, is permitted. -/
structure Represented (parameters : Parameters) (generators : SigmaGenerators)
    (input : Input) : Prop where
  G : RistrettoRep generators.G parameters.G
  H : RistrettoRep generators.H parameters.H
  P : RistrettoRep input.pubkey parameters.P
  Cct : RistrettoRep input.ciphertextCommitment parameters.Cct
  D : RistrettoRep input.handle parameters.D
  Ccomm : RistrettoRep input.commitment parameters.Ccomm

/-- The witness decrypts and opens at the same value. It contains no verifier guard. -/
def Witness (parameters : Parameters) (s x r : ZMod L) : Prop :=
  s • parameters.P = parameters.H ∧
    parameters.Cct = x • parameters.G + s • parameters.D ∧
    parameters.Ccomm = x • parameters.G + r • parameters.H

/-- The three equations documented for this protocol. -/
def Documented (parameters : Parameters) (Y0 Y1 Y2 : Edwards.RistrettoGroup)
    (c zs zx zr : ZMod L) : Prop :=
  Y0 = zs • parameters.P - c • parameters.H ∧
    Y1 = zx • parameters.G + zs • parameters.D - c • parameters.Cct ∧
    Y2 = zx • parameters.G + zr • parameters.H - c • parameters.Ccomm

/-- The residual polynomial computed by the source MSM, regrouped by folding weight. -/
def folded (parameters : Parameters) (Y0 Y1 Y2 : Edwards.RistrettoGroup)
    (c w zs zx zr : ZMod L) : Edwards.RistrettoGroup :=
  (zs • parameters.P - c • parameters.H - Y0) +
    w • (zx • parameters.G + zs • parameters.D - c • parameters.Cct - Y1) +
    (w * w) • (zx • parameters.G + zr • parameters.H - c • parameters.Ccomm - Y2)

/-- Documented equations imply the folded check for every weight, including zero. -/
theorem documented_folded (parameters : Parameters) (Y0 Y1 Y2 : Edwards.RistrettoGroup)
    (c w zs zx zr : ZMod L) (equations : Documented parameters Y0 Y1 Y2 c zs zx zr) :
    folded parameters Y0 Y1 Y2 c w zs zx zr = 0 := by
  rcases equations with ⟨h0, h1, h2⟩
  simp [folded, h0, h1, h2]

/-- Three distinct evaluations recover the documented equations. No weight must be nonzero. -/
theorem documented_of_folded (parameters : Parameters) (Y0 Y1 Y2 : Edwards.RistrettoGroup)
    (c w1 w2 w3 zs zx zr : ZMod L) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3)
    (h23 : w2 ≠ w3)
    (h1 : folded parameters Y0 Y1 Y2 c w1 zs zx zr = 0)
    (h2 : folded parameters Y0 Y1 Y2 c w2 zs zx zr = 0)
    (h3 : folded parameters Y0 Y1 Y2 c w3 zs zx zr = 0) :
    Documented parameters Y0 Y1 Y2 c zs zx zr := by
  obtain ⟨e0, e1, e2⟩ := vandermonde3 h12 h13 h23 h1 h2 h3
  exact ⟨(sub_eq_zero.mp e0).symm, (sub_eq_zero.mp e1).symm,
    (sub_eq_zero.mp e2).symm⟩

/-- **D, algebraic part:** every nonce triple satisfies the equations, without exclusions. -/
theorem algebraic_completeness (parameters : Parameters) (s x r : ZMod L)
    (witness : Witness parameters s x r) (c ys yx yr : ZMod L) :
    Documented parameters (ys • parameters.P) (yx • parameters.G + ys • parameters.D)
      (yx • parameters.G + yr • parameters.H) c (c * s + ys) (c * x + yx)
      (c * r + yr) := by
  rcases witness with ⟨hs, hct, hcomm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs]
    module
  · rw [hct]
    module
  · rw [hcomm]
    module

/-- The first challenge of the total honest transcript prefix. -/
def challenge (transcript : SigmaTranscript) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (state : transcript.State) : ZMod L :=
  scalarToField (trace transcript proof input state).1

/-- The folding challenge of the total transcript prefix. -/
def weight (transcript : SigmaTranscript) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (state : transcript.State) : ZMod L :=
  scalarToField (trace transcript proof input state).2.1

/-- Direct source arithmetic represents precisely the documented folded residual.
Only `zs` requires canonical bytes: every other stored response occurs inside a
source multiplication that reduces its operands modulo the scalar order. -/
theorem check_rep (generators : SigmaGenerators) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (parameters : Parameters)
    (represented : Represented parameters generators input)
    (Y0 Y1 Y2 : RistrettoPoint) (y0 y1 y2 : Edwards.RistrettoGroup)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1) (rep2 : RistrettoRep Y2 y2)
    (zsValid : proof.zs.WF) (c w : Scalar.Value) :
    RistrettoRep (check generators proof input Y0 Y1 Y2 c w)
      (folded parameters y0 y1 y2 (scalarToField c) (scalarToField w)
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)) := by
  let points : Vector Edwards.RistrettoGroup 11 :=
    #v[parameters.P, parameters.H, y0, parameters.G, parameters.D, parameters.Cct,
      y1, parameters.G, parameters.H, parameters.Ccomm, y2]
  have hp : ∀ j : Fin 11, RistrettoRep (msmPoints generators input Y0 Y1 Y2)[j.val]
      points[j.val] := by
    intro j
    fin_cases j
    · exact represented.P
    · exact represented.H
    · exact rep0
    · exact represented.G
    · exact represented.D
    · exact represented.Cct
    · exact rep1
    · exact represented.G
    · exact represented.H
    · exact represented.Ccomm
    · exact rep2
  have hs : ∀ j : Fin 11, (msmScalars proof c w)[j.val].WF := by
    intro j
    fin_cases j
    · exact zsValid
    · exact scalar_neg_wf c
    · exact scalar_neg_wf Scalar.ONE
    · exact scalar_mul_wf w proof.zx
    · exact scalar_mul_wf w proof.zs
    · exact scalar_mul_wf (Scalar.neg w) c
    · exact scalar_neg_wf w
    · exact scalar_mul_wf (Scalar.mul w w) proof.zx
    · exact scalar_mul_wf (Scalar.mul w w) proof.zr
    · exact scalar_mul_wf (Scalar.neg (Scalar.mul w w)) c
    · exact scalar_neg_wf (Scalar.mul w w)
  have h := ristretto_msm_repN (msmScalars proof c w)
    (msmPoints generators input Y0 Y1 Y2) (fun j => points[j.val]) hp hs
  have value : (∑ j : Fin 11, scalarToField (msmScalars proof c w)[j.val] • points[j.val]) =
      folded parameters y0 y1 y2 (scalarToField c) (scalarToField w)
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change scalarToField proof.zs • parameters.P +
      (scalarToField (Scalar.neg c) • parameters.H +
      (scalarToField (Scalar.neg Scalar.ONE) • y0 +
      (scalarToField (Scalar.mul w proof.zx) • parameters.G +
      (scalarToField (Scalar.mul w proof.zs) • parameters.D +
      (scalarToField (Scalar.mul (Scalar.neg w) c) • parameters.Cct +
      (scalarToField (Scalar.neg w) • y1 +
      (scalarToField (Scalar.mul (Scalar.mul w w) proof.zx) • parameters.G +
      (scalarToField (Scalar.mul (Scalar.mul w w) proof.zr) • parameters.H +
      (scalarToField (Scalar.mul (Scalar.neg (Scalar.mul w w)) c) • parameters.Ccomm +
      (scalarToField (Scalar.neg (Scalar.mul w w)) • y2 + 0)))))))))) = _
    simp only [scalar_mul_value,
      (scalar_neg_value c).2, (scalar_neg_value w).2, (scalar_neg_value Scalar.ONE).2,
      (scalar_neg_value (Scalar.mul w w)).2, scalar_one_value, folded]
    module
  rw [value] at h
  exact h

/-- Given successful decodes, direct acceptance is exactly the source guards and folded equation. -/
theorem verify_ok_iff_folded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (Y0 Y1 Y2 : RistrettoPoint) (y0 y1 y2 : Edwards.RistrettoGroup)
    (decode0 : RistrettoPoint.decompress proof.Y0 = some Y0)
    (decode1 : RistrettoPoint.decompress proof.Y1 = some Y1)
    (decode2 : RistrettoPoint.decompress proof.Y2 = some Y2)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1) (rep2 : RistrettoRep Y2 y2)
    (zsValid : proof.zs.WF) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      Guards proof input ∧ folded parameters y0 y1 y2 (challenge transcript proof input state)
        (weight transcript proof input state) (scalarToField proof.zs)
        (scalarToField proof.zx) (scalarToField proof.zr) = 0 := by
  rw [verify_ok_iff]
  simp only [decode0, decode1, decode2, Option.some.injEq, exists_and_left,
    exists_eq_left']
  exact and_congr_right fun _ => ristretto_is_identity_iff
    (check_rep generators proof input parameters represented Y0 Y1 Y2 y0 y1 y2
      rep0 rep1 rep2 zsValid _ _)

/-- **A, one execution:** acceptance supplies all decodes, point validity, guards and residual.
No announcement decoding, witness, nonce or nonidentity condition is assumed. -/
theorem verify_direct_pointA (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (zsValid : proof.zs.WF)
    (accepted : (verifyDirect transcript generators proof input state).1 = .ok ()) :
    Guards proof input ∧ ∃ Y0 Y1 Y2 y0 y1 y2,
      RistrettoPoint.decompress proof.Y0 = some Y0 ∧
      RistrettoPoint.decompress proof.Y1 = some Y1 ∧
      RistrettoPoint.decompress proof.Y2 = some Y2 ∧
      RistrettoRep Y0 y0 ∧ RistrettoRep Y1 y1 ∧ RistrettoRep Y2 y2 ∧
      folded parameters y0 y1 y2 (challenge transcript proof input state)
        (weight transcript proof input state) (scalarToField proof.zs)
        (scalarToField proof.zx) (scalarToField proof.zr) = 0 := by
  obtain ⟨guards, Y0, Y1, Y2, h0, h1, h2, checked⟩ :=
    (verify_ok_iff transcript generators proof input state).mp accepted
  obtain ⟨y0, rep0⟩ := ristretto_decompress_rep proof.Y0 Y0 h0
  obtain ⟨y1, rep1⟩ := ristretto_decompress_rep proof.Y1 Y1 h1
  obtain ⟨y2, rep2⟩ := ristretto_decompress_rep proof.Y2 Y2 h2
  refine ⟨guards, Y0, Y1, Y2, y0, y1, y2, h0, h1, h2, rep0, rep1, rep2, ?_⟩
  exact (ristretto_is_identity_iff
    (check_rep generators proof input parameters represented Y0 Y1 Y2 y0 y1 y2
      rep0 rep1 rep2 zsValid _ _)).mp checked

/-- **B:** the documented equations imply direct acceptance under exactly the source guards.
Representation and decoding facts are separate from those guards. Neither challenge is
required to be nonzero, and no witness or nonce premise is used. -/
theorem verify_direct_pointB (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (Y0 Y1 Y2 : RistrettoPoint) (y0 y1 y2 : Edwards.RistrettoGroup)
    (decode0 : RistrettoPoint.decompress proof.Y0 = some Y0)
    (decode1 : RistrettoPoint.decompress proof.Y1 = some Y1)
    (decode2 : RistrettoPoint.decompress proof.Y2 = some Y2)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1) (rep2 : RistrettoRep Y2 y2)
    (zsValid : proof.zs.WF) (guards : Guards proof input)
    (equations : Documented parameters y0 y1 y2 (challenge transcript proof input state)
      (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)) :
    (verifyDirect transcript generators proof input state).1 = .ok () := by
  apply (verify_ok_iff_folded transcript generators proof input state parameters represented
    Y0 Y1 Y2 y0 y1 y2 decode0 decode1 decode2 rep0 rep1 rep2 zsValid).mpr
  exact ⟨guards, documented_folded parameters y0 y1 y2 _ _ _ _ _ equations⟩

/-- **A, documented check:** three accepting executions at a common primary challenge and
distinct folding weights imply every documented equation. The same decoded announcements
are recovered from the first execution and reused without additional decoding assumptions. -/
theorem verify_direct_pointA_three (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input)
    (state1 state2 state3 : transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (accepted1 : (verifyDirect transcript generators proof input state1).1 = .ok ())
    (accepted2 : (verifyDirect transcript generators proof input state2).1 = .ok ())
    (accepted3 : (verifyDirect transcript generators proof input state3).1 = .ok ())
    (c12 : challenge transcript proof input state1 = challenge transcript proof input state2)
    (c13 : challenge transcript proof input state1 = challenge transcript proof input state3)
    (w12 : weight transcript proof input state1 ≠ weight transcript proof input state2)
    (w13 : weight transcript proof input state1 ≠ weight transcript proof input state3)
    (w23 : weight transcript proof input state2 ≠ weight transcript proof input state3) :
    ∃ Y0 Y1 Y2 y0 y1 y2,
      RistrettoPoint.decompress proof.Y0 = some Y0 ∧
      RistrettoPoint.decompress proof.Y1 = some Y1 ∧
      RistrettoPoint.decompress proof.Y2 = some Y2 ∧
      RistrettoRep Y0 y0 ∧ RistrettoRep Y1 y1 ∧ RistrettoRep Y2 y2 ∧
      Documented parameters y0 y1 y2 (challenge transcript proof input state1)
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr) := by
  obtain ⟨_, Y0, Y1, Y2, y0, y1, y2, d0, d1, d2, r0, r1, r2, e1⟩ :=
    verify_direct_pointA transcript generators proof input state1 parameters represented
      zsValid accepted1
  have e2 := ((verify_ok_iff_folded transcript generators proof input state2 parameters
    represented Y0 Y1 Y2 y0 y1 y2 d0 d1 d2 r0 r1 r2 zsValid).mp accepted2).2
  have e3 := ((verify_ok_iff_folded transcript generators proof input state3 parameters
    represented Y0 Y1 Y2 y0 y1 y2 d0 d1 d2 r0 r1 r2 zsValid).mp accepted3).2
  rw [← c12] at e2
  rw [← c13] at e3
  exact ⟨Y0, Y1, Y2, y0, y1, y2, d0, d1, d2, r0, r1, r2,
    documented_of_folded parameters y0 y1 y2 _ _ _ _ _ _ _ w12 w13 w23 e1 e2 e3⟩

end Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality
