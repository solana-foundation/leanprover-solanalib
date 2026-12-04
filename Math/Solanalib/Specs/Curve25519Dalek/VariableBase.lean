module

public import Solanalib.Specs.Curve25519Dalek.ConstantTimeStraus

@[expose] public section

/-!
# Direct serial variable-base multiplication

The source unrolls the highest radix-sixteen digit and then repeats four projective
doublings followed by cached addition. These conversions differ from repeatedly applying
extended-point doubling; this transcription retains the actual source sequence.
-/

namespace Solanalib.Specs.Curve25519Dalek.VariableBase

/-- The source descending loop after its separately evaluated highest digit. -/
def loop (digits : Scalar.Radix16) (table : LookupTable) :
    (count : Nat) → count ≤ 63 → CompletedPoint → CompletedPoint
  | 0, _, t => t
  | count + 1, bounded, t =>
    let q := t.as_projective.double4.as_extended
    let t := q.add_niels (table.select (digits[count]'(by omega)))
    loop digits table count (by omega) t

/-- Source serial `variable_base::mul`, with the point and scalar in source argument order. -/
def mul (point : EdwardsPoint) (scalar : Scalar.Value) : EdwardsPoint :=
  let table := LookupTable.ofPoint point
  let digits := Scalar.as_radix_16 scalar
  let t := EdwardsPoint.identity.add_niels (table.select digits[63])
  (loop digits table 63 (by decide) t).as_extended

end Solanalib.Specs.Curve25519Dalek.VariableBase
