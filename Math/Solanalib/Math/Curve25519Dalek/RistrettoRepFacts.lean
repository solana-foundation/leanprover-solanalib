import Solanalib.Math.Curve25519Dalek.RistrettoRoundtrip

/-!
# Facts about the direct Ristretto representation

Representation fixes the mathematical point uniquely. `EncodedPoint` records only that
bytes were produced by compression of a valid representation. In particular it includes
the identity and does not impose any verifier guard or any nonzero nonce condition.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

/-- Nonzero projective scale makes the affine interpretation unique. -/
theorem extended_rep_unique {raw : EdwardsPoint} {P Q : Point Ed25519}
    (hP : ExtendedRep raw P) (hQ : ExtendedRep raw Q) : P = Q := by
  apply Point.ext
  · exact mul_right_cancel₀ hP.z_ne (hP.x_eq.symm.trans hQ.x_eq)
  · exact mul_right_cancel₀ hP.z_ne (hP.y_eq.symm.trans hQ.y_eq)

/-- A fixed valid direct representation determines one Ristretto quotient value. -/
theorem ristretto_rep_unique {raw : RistrettoPoint} {g h : RistrettoGroup}
    (hg : RistrettoRep raw g) (hh : RistrettoRep raw h) : g = h := by
  obtain ⟨P, repP, valueP⟩ := hg
  obtain ⟨Q, repQ, valueQ⟩ := hh
  have equal : P = Q := Subtype.ext (extended_rep_unique repP repQ)
  rw [← valueP, ← valueQ, equal]

/-- Bytes produced by the actual compressor from a valid representation of `g`.
This relation contains no identity rejection or nonzero assumption. -/
def EncodedPoint (bytes : Vector UInt8 32) (g : RistrettoGroup) : Prop :=
  ∃ raw : RistrettoPoint, RistrettoRep raw g ∧ bytes = raw.compress

/-- Compressing any valid representation supplies its honest encoding relation. -/
theorem encoded_point_compress {raw : RistrettoPoint} {g : RistrettoGroup}
    (valid : RistrettoRep raw g) : EncodedPoint raw.compress g :=
  ⟨raw, valid, rfl⟩

/-- Zero is admitted by the encoding relation just as every other represented point is. -/
theorem encoded_point_zero : EncodedPoint RistrettoPoint.identity.compress 0 :=
  encoded_point_compress ⟨0, extended_identity_rep, rfl⟩

/-- An honest source encoding is the identity bytes exactly when its group value is zero. -/
theorem encoded_point_identity_iff {bytes : Vector UInt8 32} {g : RistrettoGroup}
    (encoded : EncodedPoint bytes g) : bytes = Vector.replicate 32 (0 : UInt8) ↔ g = 0 := by
  obtain ⟨raw, valid, rfl⟩ := encoded
  exact ristretto_compress_eq_zero_iff valid

/-- The canonical identity bytes are admitted by the honest encoding relation. -/
theorem encoded_point_compressed_identity : EncodedPoint (Vector.replicate 32 (0 : UInt8)) 0 := by
  have equality := (encoded_point_identity_iff encoded_point_zero).mpr rfl
  rw [← equality]
  exact encoded_point_zero

/-- Honest source compression always decodes and preserves the represented quotient value. -/
theorem encoded_point_decode {bytes : Vector UInt8 32} {g : RistrettoGroup}
    (encoded : EncodedPoint bytes g) :
    ∃ raw : RistrettoPoint, RistrettoPoint.decompress bytes = some raw ∧ RistrettoRep raw g := by
  obtain ⟨raw, valid, rfl⟩ := encoded
  exact ristretto_decompress_compress valid

/-- An observed successful decoding of honest bytes represents their stated group value. -/
theorem encoded_point_decode_rep {bytes : Vector UInt8 32} {g : RistrettoGroup}
    {raw : RistrettoPoint} (encoded : EncodedPoint bytes g)
    (decoded : RistrettoPoint.decompress bytes = some raw) : RistrettoRep raw g := by
  obtain ⟨actual, result, valid⟩ := encoded_point_decode encoded
  have same : actual = raw := Option.some.inj (result.symm.trans decoded)
  exact same ▸ valid

/-- One honest byte encoding cannot denote two different Ristretto quotient values. -/
theorem encoded_point_unique {bytes : Vector UInt8 32} {g h : RistrettoGroup}
    (hg : EncodedPoint bytes g) (hh : EncodedPoint bytes h) : g = h := by
  obtain ⟨raw, decoded, valid⟩ := encoded_point_decode hg
  exact ristretto_rep_unique valid (encoded_point_decode_rep hh decoded)

end Solanalib.Math.Curve25519Dalek
