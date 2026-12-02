// Test-only access to the exact original modules. All fields and constructors used
// here are pub(crate) in Dalek 4.1.3. There are no casts, transmutes or unsafe blocks.
use crate::backend::serial::scalar_mul::straus::Straus;
use crate::backend::serial::u64::field::FieldElement51;
use crate::traits::{ValidityCheck, VartimeMultiscalarMul};
use crate::{EdwardsPoint, RistrettoPoint, Scalar};

pub(crate) fn raw_point(limbs: [u64; 20]) -> RistrettoPoint {
    assert!(limbs.iter().all(|limb| *limb < (1u64 << 53)));
    let coordinate =
        |offset| FieldElement51::from_limbs(core::array::from_fn(|index| limbs[offset + index]));
    let point = EdwardsPoint {
        X: coordinate(0),
        Y: coordinate(5),
        Z: coordinate(10),
        T: coordinate(15),
    };
    // The independent fixture generator checks these relations in the prime field
    // and establishes the Ristretto lift by scaling an already valid representative.
    assert!(point.Z != FieldElement51::ZERO);
    assert!(point.is_valid());
    RistrettoPoint(point)
}

pub(crate) fn vartime_straus(scalars: &[Scalar], points: &[RistrettoPoint]) -> RistrettoPoint {
    assert_eq!(scalars.len(), points.len());
    // Deliberately call the unchanged internal width-5 implementation. The public
    // dispatcher selects Pippenger at 190 terms, so this is a distinct test operation.
    RistrettoPoint(
        Straus::optional_multiscalar_mul(scalars.iter(), points.iter().map(|point| Some(point.0)))
            .expect("every fixture supplies a point"),
    )
}

pub(crate) fn coordinate_limbs(point: &RistrettoPoint) -> [u64; 20] {
    let coordinates = [point.0.X.0, point.0.Y.0, point.0.Z.0, point.0.T.0];
    core::array::from_fn(|index| coordinates[index / 5][index % 5])
}
