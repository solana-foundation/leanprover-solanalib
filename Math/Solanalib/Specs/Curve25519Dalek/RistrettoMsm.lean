module

public import Solanalib.Specs.Curve25519Dalek.Ristretto
public import Solanalib.Specs.Curve25519Dalek.StrausGeneric

@[expose] public section

/-!
# Direct Ristretto variable-time multiplication for verifier inputs

The Ristretto wrapper delegates to the concrete serial Straus implementation, retaining the
source wrapper/unwrapper operations. Input lengths agree by construction at the verifier
call sites. This is the serial path selected for those calls, not a model of backend dispatch.
-/

namespace Solanalib.Specs.Curve25519Dalek.RistrettoPoint

/-- Source Ristretto multiplication through the selected serial variable-time backend. -/
def vartimeMultiscalarMulN {n : Nat} (scalars : Vector Scalar.Value n)
    (points : Vector RistrettoPoint n) : RistrettoPoint :=
  ⟨Straus.vartimeMultiscalarMulN scalars (points.map RistrettoPoint.point)⟩

end Solanalib.Specs.Curve25519Dalek.RistrettoPoint
