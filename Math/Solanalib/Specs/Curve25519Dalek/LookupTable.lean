module

public import Solanalib.Specs.Curve25519Dalek.CurveModels

@[expose] public section

/-!
# Direct radix-sixteen lookup table

The projective specialization of `LookupTable` in curve25519-dalek 4.1.3 `src/window.rs`.
Construction performs the seven ascending writes of `[P, 2P, ..., 8P]`. Selection retains
the eight-entry scan, coordinate-wise conditional assignment and final cached-point
negation. These functions describe returned values; they make no claim about execution time.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- Source conditional assignment performs one field selection for each cached coordinate. -/
def ProjectiveNielsPoint.conditionalAssign (a b : ProjectiveNielsPoint) (choice : Bool) :
    ProjectiveNielsPoint :=
  ⟨FieldElement51.conditionalSelect a.Y_plus_X b.Y_plus_X choice,
    FieldElement51.conditionalSelect a.Y_minus_X b.Y_minus_X choice,
    FieldElement51.conditionalSelect a.Z b.Z choice,
    FieldElement51.conditionalSelect a.T2d b.T2d choice⟩

/-- Source cached-point negation swaps the first two fields and negates the fourth. -/
def ProjectiveNielsPoint.negate (a : ProjectiveNielsPoint) : ProjectiveNielsPoint :=
  ⟨a.Y_minus_X, a.Y_plus_X, a.Z, FieldElement51.negate a.T2d⟩

/-- The source blanket conditional-negation implementation selects the computed negation. -/
def ProjectiveNielsPoint.conditionalNegate (a : ProjectiveNielsPoint) (choice : Bool) :
    ProjectiveNielsPoint :=
  a.conditionalAssign a.negate choice

/-- Source storage for the eight consecutive positive multiples. -/
abbrev LookupTable := Vector ProjectiveNielsPoint 8

namespace LookupTable

/-- The first `count` writes of the source construction loop. -/
def fill (a : EdwardsPoint) (initial : LookupTable) :
    (count : Nat) → count ≤ 7 → LookupTable
  | 0, _ => initial
  | count + 1, bound =>
    let table := fill a initial count (by omega)
    table.set (count + 1)
      ((a.add_niels (table[count]'(by omega))).as_extended.as_projective_niels)
      (by omega)

/-- Source `From<&EdwardsPoint>` for the radix-sixteen projective table. -/
def ofPoint (a : EdwardsPoint) : LookupTable :=
  fill a (Vector.replicate 8 a.as_projective_niels) 7 (by decide)

/-- Signed wrapping casts used by the source digit and its widened arithmetic. -/
def signedCast (bits : Nat) (x : Int) : Int :=
  (x + 2^(bits - 1)) % 2^bits - 2^(bits - 1)

/-- The exact widened shift/XOR calculation and final unsigned casts in `select`. -/
def digitParts (x : Int) : Nat × Bool :=
  let x := signedCast 16 (signedCast 8 x)
  let xmask := signedCast 16 (x >>> 7)
  let sum := BitVec.ofInt 16 (signedCast 16 (x + xmask))
  let xabs := (sum ^^^ BitVec.ofInt 16 xmask).toInt
  let magnitude := (xabs % 2^16).toNat
  let lowBit := (BitVec.ofInt 16 xmask &&& BitVec.ofNat 16 1).toInt
  let negMask := (lowBit % 2^8).toNat
  (magnitude, negMask == 1)

/-- The first `count` conditional assignments of the fixed eight-entry source scan. -/
def scan (table : LookupTable) (magnitude : Nat) :
    (count : Nat) → count ≤ 8 → ProjectiveNielsPoint
  | 0, _ => ProjectiveNielsPoint.identity
  | count + 1, bound =>
    let selected := scan table magnitude count (by omega)
    let choice := magnitude == (count + 1) % 2^16
    selected.conditionalAssign (table[count]'(by omega)) choice

/-- Source table selection, including its full scan and final conditional negation. -/
def select (table : LookupTable) (x : Int) : ProjectiveNielsPoint :=
  let parts := digitParts x
  let selected := scan table parts.1 8 (by decide)
  selected.conditionalNegate parts.2

end LookupTable

end Solanalib.Specs.Curve25519Dalek
