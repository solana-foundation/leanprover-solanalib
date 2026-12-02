module

public import Solanalib.Specs.Curve25519Dalek.Scalar

@[expose] public section

/-!
# Dalek scalar construction from machine integers

The `From<u64>` implementation in curve25519-dalek 4.1.3 copies the eight little-endian
bytes of the integer into a zero-filled 32-byte buffer. The direct pure operation retains
those byte positions and does not introduce a scalar reduction.
See `source-notes/functional-zk-verifiers.md` and `licenses/curve25519-dalek.txt`.
-/

namespace Solanalib.Specs.Curve25519Dalek.Scalar

/-- `From<u64>::from`: copy eight little-endian bytes, leaving the other 24 bytes zero. -/
def from_u64 (value : UInt64) : Value :=
  let s_bytes := Vector.replicate 32 (0 : UInt8)
  let x_bytes := Vector.ofFn fun i : Fin 8 => UInt8.ofNat (value.toNat / 2^(8 * i.val))
  let s_bytes := s_bytes.set 0 x_bytes[0]
  let s_bytes := s_bytes.set 1 x_bytes[1]
  let s_bytes := s_bytes.set 2 x_bytes[2]
  let s_bytes := s_bytes.set 3 x_bytes[3]
  let s_bytes := s_bytes.set 4 x_bytes[4]
  let s_bytes := s_bytes.set 5 x_bytes[5]
  let s_bytes := s_bytes.set 6 x_bytes[6]
  let s_bytes := s_bytes.set 7 x_bytes[7]
  ⟨s_bytes⟩

end Solanalib.Specs.Curve25519Dalek.Scalar
