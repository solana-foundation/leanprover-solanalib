use curve25519_dalek::{
    ristretto::{CompressedRistretto, RistrettoPoint},
    scalar::Scalar,
    traits::{IsIdentity, MultiscalarMul, VartimeMultiscalarMul},
};
use std::{
    collections::HashMap,
    format,
    io::{self, BufRead},
    println,
    string::{String, ToString},
    vec::Vec,
};

fn decode_bytes(input: &str) -> [u8; 32] {
    assert_eq!(input.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&input[2 * i..2 * i + 2], 16).unwrap())
}

fn scalar(mode: &str, encoded: &str) -> Scalar {
    let bytes = decode_bytes(encoded);
    match mode {
        "canonical" => Option::<Scalar>::from(Scalar::from_canonical_bytes(bytes))
            .expect("fixture scalar is not canonical"),
        "reduce" => Scalar::from_bytes_mod_order(bytes),
        _ => panic!("unknown scalar constructor: {mode}"),
    }
}

fn decoded_point(encoded: &str) -> RistrettoPoint {
    CompressedRistretto(decode_bytes(encoded))
        .decompress()
        .expect("fixture point is not a valid canonical encoding")
}

fn raw_point(encoded: &str) -> RistrettoPoint {
    let limbs: Vec<u64> = encoded
        .split('.')
        .map(|limb| limb.parse().unwrap())
        .collect();
    let limbs: [u64; 20] = limbs.try_into().expect("raw point needs twenty limbs");
    assert!(limbs.iter().all(|limb| *limb < (1u64 << 53)));
    #[cfg(solanalib_raw_binding)]
    return crate::raw_binding::raw_point(limbs);
    #[cfg(not(solanalib_raw_binding))]
    panic!("raw coordinates require the separate original-module test binding");
}

// Public recipes retain intermediate source representations. Raw recipes are accepted
// only by the separately authenticated binding; the registry crate is never changed.
fn point(recipe: &str) -> RistrettoPoint {
    let fields: Vec<_> = recipe.split('/').collect();
    match fields.as_slice() {
        ["d", encoded] => decoded_point(encoded),
        ["a", left, right] => decoded_point(left) + decoded_point(right),
        ["s", left, right] => decoded_point(left) - decoded_point(right),
        ["m", encoded, weight] => decoded_point(encoded) * scalar("canonical", weight),
        ["t", encoded] => {
            let point = decoded_point(encoded);
            // For the decoded basepoint this is a nonzero Edwards torsion representative
            // of the Ristretto identity, produced entirely through the public API.
            point * (-Scalar::ONE) + point
        }
        ["r", limbs] => raw_point(limbs),
        [kind @ ("q" | "qr"), start, operations @ ..] => {
            let mut value = if *kind == "q" {
                decoded_point(start)
            } else {
                raw_point(start)
            };
            for operation in operations {
                let (kind, argument) = operation.split_once(':').expect("invalid sequence step");
                value = match kind {
                    "a" => value + decoded_point(argument),
                    "s" => value - decoded_point(argument),
                    "m" => value * scalar("canonical", argument),
                    "r" => value * scalar("reduce", argument),
                    _ => panic!("invalid sequence operation: {kind}"),
                };
            }
            value
        }
        _ => panic!("invalid point recipe: {recipe}"),
    }
}

fn scalars(mode: &str, values: &str) -> Vec<Scalar> {
    if values == "-" {
        Vec::new()
    } else {
        values.split(',').map(|value| scalar(mode, value)).collect()
    }
}

fn points(values: &str, cache: &HashMap<String, RistrettoPoint>) -> Vec<RistrettoPoint> {
    if values == "-" {
        Vec::new()
    } else {
        values.split(',').map(|recipe| cache[recipe]).collect()
    }
}

fn evaluate(
    operation: &str,
    left: &str,
    right: &str,
    cache: &HashMap<String, RistrettoPoint>,
) -> RistrettoPoint {
    match operation {
        "observe" => cache[left],
        "add" => cache[left] + cache[right],
        "sub" => cache[left] - cache[right],
        _ => {
            let (kind, mode) = operation.split_once('-').expect("invalid operation");
            match kind {
                "mul" => cache[right] * scalar(mode, left),
                "vt" | "ct" | "straus" => {
                    let scalars = scalars(mode, left);
                    let points = points(right, cache);
                    assert_eq!(scalars.len(), points.len());
                    if kind == "vt" {
                        // Public variable-time cases select the serial Straus branch.
                        assert!(scalars.len() < 190);
                        RistrettoPoint::vartime_multiscalar_mul(scalars.iter(), points.iter())
                    } else if kind == "ct" {
                        RistrettoPoint::multiscalar_mul(scalars.iter(), points.iter())
                    } else {
                        #[cfg(solanalib_raw_binding)]
                        return crate::raw_binding::vartime_straus(&scalars, &points);
                        #[cfg(not(solanalib_raw_binding))]
                        panic!("explicit Straus requires the separate original-module binding");
                    }
                }
                _ => panic!("unknown operation: {operation}"),
            }
        }
    }
}

fn observe(point: RistrettoPoint) -> String {
    let encoded: String = point
        .compress()
        .as_bytes()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let observed = format!("{encoded}|{}", u8::from(point.is_identity()));
    #[cfg(solanalib_raw_binding)]
    {
        let limbs = crate::raw_binding::coordinate_limbs(&point)
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(".");
        return format!("{observed}|{limbs}");
    }
    #[cfg(not(solanalib_raw_binding))]
    observed
}

pub(crate) fn main() {
    let lines: Vec<String> = io::stdin().lock().lines().map(Result::unwrap).collect();
    let mut cache = HashMap::new();
    for line in &lines {
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 5);
        let recipes: Vec<_> = match fields[1] {
            "observe" => std::vec![fields[2]],
            "add" | "sub" => std::vec![fields[2], fields[3]],
            operation if operation.starts_with("mul-") => std::vec![fields[3]],
            _ if fields[3] == "-" => Vec::new(),
            _ => fields[3].split(',').collect(),
        };
        for recipe in recipes {
            if !cache.contains_key(recipe) {
                cache.insert(recipe.to_string(), point(recipe));
            }
        }
    }
    for line in lines {
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 5);
        // The expected-value column is deliberately never read.
        let result = evaluate(fields[1], fields[2], fields[3], &cache);
        println!("{}\t{}", fields[0], observe(result));
    }
}
