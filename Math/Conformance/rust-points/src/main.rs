use curve25519_dalek::{
    ristretto::{CompressedRistretto, RistrettoPoint},
    scalar::Scalar,
    traits::{IsIdentity, VartimeMultiscalarMul},
};
use std::io::{self, BufRead};

fn decode(input: &str) -> [u8; 32] {
    assert_eq!(input.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&input[2 * i..2 * i + 2], 16).unwrap())
}

fn observe(point: Option<RistrettoPoint>) -> String {
    match point {
        None => "none".to_owned(),
        Some(point) => {
            let encoded: String = point.compress().as_bytes().iter()
                .map(|byte| format!("{byte:02x}")).collect();
            format!("{encoded}|{}", u8::from(point.is_identity()))
        }
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 5);
        let result = match fields[1] {
            "decode" => CompressedRistretto(decode(fields[2])).decompress(),
            "msm" => {
                let scalars: Vec<_> = fields[2].split(',')
                    .map(|s| Scalar::from_bytes_mod_order(decode(s))).collect();
                let points: Vec<_> = fields[3].split(',')
                    .map(|p| CompressedRistretto(decode(p)).decompress()).collect();
                assert_eq!(scalars.len(), 3);
                assert_eq!(points.len(), 3);
                RistrettoPoint::optional_multiscalar_mul(scalars, points)
            }
            operation => panic!("unknown operation: {operation}"),
        };
        println!("{}\t{}", fields[0], observe(result));
    }
}
