module

public import Solanalib.Specs.Curve25519Dalek.NafLookupTable
public import Solanalib.Specs.Curve25519Dalek.ScalarNaf

@[expose] public section

/-!
# Direct serial three-term Straus multiplication

The three-term variable-time verifier call selects serial Straus in curve25519-dalek 4.1.3.
This retains width-five recoding, the odd-multiple tables, all 256 descending columns, and
the source completed/projective conversions. The three zipped inner-loop iterations are
written explicitly because this entry point has exactly three scalars and three points.
-/

namespace Solanalib.Specs.Curve25519Dalek.Straus

/-- One signed digit uses the separate source addition or subtraction body. -/
def addDigit (t : CompletedPoint) (table : NafLookupTable5) (digit : Int) : CompletedPoint :=
  if 0 < digit then t.as_extended.add_niels (table.select digit.toNat)
  else if digit < 0 then t.as_extended.sub_niels (table.select (-digit).toNat)
  else t

/-- The three zipped iterations of one source column, in source input order. -/
def column (nafs : Vector Scalar.Naf5 3) (tables : Vector NafLookupTable5 3)
    (i : Fin 256) (t : CompletedPoint) : CompletedPoint :=
  let t := addDigit t tables[0] nafs[0][i.val]
  let t := addDigit t tables[1] nafs[1][i.val]
  addDigit t tables[2] nafs[2][i.val]

/-- The source descending 256-column loop, with the count bound erased at runtime. -/
def loop (nafs : Vector Scalar.Naf5 3) (tables : Vector NafLookupTable5 3) :
    (count : Nat) → count ≤ 256 → ProjectivePoint → ProjectivePoint
  | 0, _, r => r
  | count + 1, bounded, r =>
    let t := column nafs tables ⟨count, by omega⟩ r.double
    loop nafs tables count (by omega) t.as_projective

/-- The concrete source Straus path used by the three-term verifier. -/
def vartimeMultiscalarMul (scalars : Vector Scalar.Value 3)
    (points : Vector EdwardsPoint 3) : EdwardsPoint :=
  let nafs := scalars.map Scalar.non_adjacent_form5
  let tables := points.map NafLookupTable5.ofPoint
  (loop nafs tables 256 (by decide) ProjectivePoint.identity).as_extended

end Solanalib.Specs.Curve25519Dalek.Straus
