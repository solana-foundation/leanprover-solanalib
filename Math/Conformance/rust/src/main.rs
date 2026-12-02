use curve25519_dalek::scalar::Scalar;
use std::io::{self, BufRead};

fn decode<const N: usize>(input: &str) -> [u8; N] {
    assert_eq!(input.len(), N * 2);
    std::array::from_fn(|i| u8::from_str_radix(&input[2 * i..2 * i + 2], 16).unwrap())
}

fn encode(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn canonical_arithmetic(operation: &str, left: &str, right: &str) -> String {
    let Some(a) = Option::<Scalar>::from(Scalar::from_canonical_bytes(decode(left))) else {
        return "none".to_owned();
    };
    if operation == "canonical-neg" {
        return encode((-a).as_bytes());
    }
    let Some(b) = Option::<Scalar>::from(Scalar::from_canonical_bytes(decode(right))) else {
        return "none".to_owned();
    };
    let value = match operation {
        "canonical-add" => a + b,
        "canonical-sub" => a - b,
        "canonical-mul" => a * b,
        _ => panic!("unknown canonical operation: {operation}"),
    };
    encode(value.as_bytes())
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 5);
        let output = match fields[1] {
            "wide" => encode(Scalar::from_bytes_mod_order_wide(&decode(fields[2])).as_bytes()),
            "u64" => encode(Scalar::from(u64::from_le_bytes(decode(fields[2]))).as_bytes()),
            "canonical" => {
                match Option::<Scalar>::from(Scalar::from_canonical_bytes(decode(fields[2]))) {
                    Some(value) => encode(value.as_bytes()),
                    None => "none".to_owned(),
                }
            }
            operation if operation.starts_with("canonical-") => {
                canonical_arithmetic(operation, fields[2], fields[3])
            }
            operation => {
                let a = Scalar::from_bytes_mod_order(decode(fields[2]));
                let b = Scalar::from_bytes_mod_order(decode(fields[3]));
                let value = match operation {
                    "reduce" => a,
                    "add" => a + b,
                    "sub" => a - b,
                    "mul" => a * b,
                    "neg" => -a,
                    _ => panic!("unknown operation: {operation}"),
                };
                encode(value.as_bytes())
            }
        };
        println!("{}\t{}", fields[0], output);
    }
}
