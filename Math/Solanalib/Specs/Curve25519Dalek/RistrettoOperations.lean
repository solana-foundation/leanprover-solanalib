module

public import Solanalib.Specs.Curve25519Dalek.Ristretto
public import Solanalib.Specs.Curve25519Dalek.VariableBase

@[expose] public section

/-!
# Direct Ristretto addition and constant-time scalar operations

The public Ristretto wrappers retain the serial Edwards operations selected in the source.
Addition and subtraction convert the right operand to cached coordinates, variable-base
multiplication uses the separate unrolled radix-sixteen routine, and multiscalar
multiplication uses the constant-time Straus routine.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- Source extended-point addition. -/
def EdwardsPoint.add (a b : EdwardsPoint) : EdwardsPoint :=
  (a.add_niels b.as_projective_niels).as_extended

/-- Source extended-point subtraction. -/
def EdwardsPoint.sub (a b : EdwardsPoint) : EdwardsPoint :=
  (a.sub_niels b.as_projective_niels).as_extended

/-- Source Ristretto addition. -/
def RistrettoPoint.add (a b : RistrettoPoint) : RistrettoPoint := ⟨a.point.add b.point⟩

/-- Source Ristretto subtraction. -/
def RistrettoPoint.sub (a b : RistrettoPoint) : RistrettoPoint := ⟨a.point.sub b.point⟩

/-- Source variable-base scalar multiplication; the scalar argument comes first. -/
def RistrettoPoint.scalarMul (scalar : Scalar.Value) (point : RistrettoPoint) :
    RistrettoPoint := ⟨VariableBase.mul point.point scalar⟩

/-- Source constant-time multiscalar multiplication on equal-length vectors. -/
def RistrettoPoint.multiscalarMulN {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector RistrettoPoint n) : RistrettoPoint :=
  ⟨ConstantTimeStraus.multiscalarMulN scalars (points.map RistrettoPoint.point)⟩

end Solanalib.Specs.Curve25519Dalek
