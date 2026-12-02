module

public import Solanalib.Specs.Curve25519Dalek.Field

@[expose] public section

/-!
# Direct serial curve coordinates

Functional transcription of the coordinate types and operations used by the serial Straus
path in curve25519-dalek 4.1.3. Conversions, doubling, addition and subtraction retain the
source field operations and their order; every coordinate is the direct five-limb value.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- Source projective coordinates `(X : Y : Z)`. -/
structure ProjectivePoint where
  X : FieldElement51
  Y : FieldElement51
  Z : FieldElement51
  deriving Repr, DecidableEq

/-- Source completed coordinates `((X : Z), (Y : T))`. -/
structure CompletedPoint where
  X : FieldElement51
  Y : FieldElement51
  Z : FieldElement51
  T : FieldElement51
  deriving Repr, DecidableEq

/-- Source extended Edwards coordinates, with the redundant product coordinate `T`. -/
structure EdwardsPoint where
  X : FieldElement51
  Y : FieldElement51
  Z : FieldElement51
  T : FieldElement51
  deriving Repr, DecidableEq

/-- Source cached coordinates used for odd multiples in the width-five lookup table. -/
structure ProjectiveNielsPoint where
  Y_plus_X : FieldElement51
  Y_minus_X : FieldElement51
  Z : FieldElement51
  T2d : FieldElement51
  deriving Repr, DecidableEq

/-- Coordinate-wise source representation bound. -/
def ProjectivePoint.Bounded (a : ProjectivePoint) (bits : Nat) : Prop :=
  a.X.Bounded bits ∧ a.Y.Bounded bits ∧ a.Z.Bounded bits

/-- Coordinate-wise source representation bound. -/
def CompletedPoint.Bounded (a : CompletedPoint) (bits : Nat) : Prop :=
  a.X.Bounded bits ∧ a.Y.Bounded bits ∧ a.Z.Bounded bits ∧ a.T.Bounded bits

/-- Coordinate-wise source representation bound. -/
def EdwardsPoint.Bounded (a : EdwardsPoint) (bits : Nat) : Prop :=
  a.X.Bounded bits ∧ a.Y.Bounded bits ∧ a.Z.Bounded bits ∧ a.T.Bounded bits

/-- Coordinate-wise source representation bound. -/
def ProjectiveNielsPoint.Bounded (a : ProjectiveNielsPoint) (bits : Nat) : Prop :=
  a.Y_plus_X.Bounded bits ∧ a.Y_minus_X.Bounded bits ∧ a.Z.Bounded bits ∧
    a.T2d.Bounded bits

/-- Source projective identity. -/
def ProjectivePoint.identity : ProjectivePoint :=
  ⟨FieldElement51.ZERO, FieldElement51.ONE, FieldElement51.ONE⟩

/-- Source extended identity. -/
def EdwardsPoint.identity : EdwardsPoint :=
  ⟨FieldElement51.ZERO, FieldElement51.ONE, FieldElement51.ONE, FieldElement51.ZERO⟩

/-- Source cached identity, also used by its `Default` implementation. -/
def ProjectiveNielsPoint.identity : ProjectiveNielsPoint :=
  ⟨FieldElement51.ONE, FieldElement51.ONE, FieldElement51.ONE, FieldElement51.ZERO⟩

/-- The source cached-coordinate default is its identity representation. -/
instance : Inhabited ProjectiveNielsPoint := ⟨ProjectiveNielsPoint.identity⟩

/-- Source projective-to-extended conversion. -/
def ProjectivePoint.as_extended (a : ProjectivePoint) : EdwardsPoint :=
  ⟨FieldElement51.mul a.X a.Z, FieldElement51.mul a.Y a.Z,
    FieldElement51.square a.Z, FieldElement51.mul a.X a.Y⟩

/-- Source completed-to-projective conversion. -/
def CompletedPoint.as_projective (a : CompletedPoint) : ProjectivePoint :=
  ⟨FieldElement51.mul a.X a.T, FieldElement51.mul a.Y a.Z,
    FieldElement51.mul a.Z a.T⟩

/-- Source completed-to-extended conversion. -/
def CompletedPoint.as_extended (a : CompletedPoint) : EdwardsPoint :=
  ⟨FieldElement51.mul a.X a.T, FieldElement51.mul a.Y a.Z,
    FieldElement51.mul a.Z a.T, FieldElement51.mul a.X a.Y⟩

/-- Source extended-to-projective projection. -/
def EdwardsPoint.as_projective (a : EdwardsPoint) : ProjectivePoint := ⟨a.X, a.Y, a.Z⟩

/-- Source cached-coordinate conversion. -/
def EdwardsPoint.as_projective_niels (a : EdwardsPoint) : ProjectiveNielsPoint :=
  ⟨FieldElement51.add a.Y a.X, FieldElement51.sub a.Y a.X, a.Z,
    FieldElement51.mul a.T Constants.EDWARDS_D2⟩

/-- Source projective doubling, including its specialized square operations. -/
def ProjectivePoint.double (a : ProjectivePoint) : CompletedPoint :=
  let XX := FieldElement51.square a.X
  let YY := FieldElement51.square a.Y
  let ZZ2 := FieldElement51.square2 a.Z
  let X_plus_Y := FieldElement51.add a.X a.Y
  let X_plus_Y_sq := FieldElement51.square X_plus_Y
  let YY_plus_XX := FieldElement51.add YY XX
  let YY_minus_XX := FieldElement51.sub YY XX
  ⟨FieldElement51.sub X_plus_Y_sq YY_plus_XX, YY_plus_XX, YY_minus_XX,
    FieldElement51.sub ZZ2 YY_minus_XX⟩

/-- Source extended doubling uses the same projective operation. -/
def EdwardsPoint.double (a : EdwardsPoint) : EdwardsPoint :=
  a.as_projective.double.as_extended

/-- Source addition of an extended point and cached projective point. -/
def EdwardsPoint.add_niels (a : EdwardsPoint) (b : ProjectiveNielsPoint) : CompletedPoint :=
  let Y_plus_X := FieldElement51.add a.Y a.X
  let Y_minus_X := FieldElement51.sub a.Y a.X
  let PP := FieldElement51.mul Y_plus_X b.Y_plus_X
  let MM := FieldElement51.mul Y_minus_X b.Y_minus_X
  let TT2d := FieldElement51.mul a.T b.T2d
  let ZZ := FieldElement51.mul a.Z b.Z
  let ZZ2 := FieldElement51.add ZZ ZZ
  ⟨FieldElement51.sub PP MM, FieldElement51.add PP MM,
    FieldElement51.add ZZ2 TT2d, FieldElement51.sub ZZ2 TT2d⟩

/-- Source subtraction retains its separate multiplication and sign order. -/
def EdwardsPoint.sub_niels (a : EdwardsPoint) (b : ProjectiveNielsPoint) : CompletedPoint :=
  let Y_plus_X := FieldElement51.add a.Y a.X
  let Y_minus_X := FieldElement51.sub a.Y a.X
  let PM := FieldElement51.mul Y_plus_X b.Y_minus_X
  let MP := FieldElement51.mul Y_minus_X b.Y_plus_X
  let TT2d := FieldElement51.mul a.T b.T2d
  let ZZ := FieldElement51.mul a.Z b.Z
  let ZZ2 := FieldElement51.add ZZ ZZ
  ⟨FieldElement51.sub PM MP, FieldElement51.add PM MP,
    FieldElement51.sub ZZ2 TT2d, FieldElement51.add ZZ2 TT2d⟩

end Solanalib.Specs.Curve25519Dalek
