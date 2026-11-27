//! Native immutable hint sources through Clean's emitter and scheduler.
//! This checks source-queue authentication, independently of SP1's complete HINT_READ execution.

extern crate alloc;

#[path = "support/backend.rs"]
mod backend;

use backend::{assert_backend_rejection, config, fixed_trace, physical_reference};
use clean_backend::{EnsembleKey, GeneratedAirSpec};
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear as F;
use p3_matrix::Matrix;
use serde_json::Value;

macro_rules! generated {
    ($module:ident, $file:expr) => {
        #[allow(dead_code, unused_imports, unused_variables, unused_parens)]
        mod $module {
            include!(concat!(env!("CLEAN_ENSEMBLE_EXPORT_DIR"), "/", $file));
        }
    };
}
generated!(target_suffix, "hint_target_suffix.rs");
generated!(nodes, "hint_nodes.rs");
generated!(words, "hint_words.rs");
generated!(nodes_empty, "hint_nodes_empty.rs");
generated!(words_empty, "hint_words_empty.rs");
generated!(nodes_unused, "hint_nodes_unused.rs");
generated!(words_unused, "hint_words_unused.rs");

// Independent literal input, not the generated fixed rows or Lean's reference inventory.
const HINTS: [&[u8]; 3] = [
    &[17, 34, 51, 68, 85, 102, 119, 136, 153, 170],
    &[1, 2, 3, 4, 5, 6, 7, 8],
    &[],
];

fn limbs(value: u64, width: usize) -> Vec<F> {
    (0..width)
        .map(|index| F::from_u64((value >> (16 * index)) & 0xffff))
        .collect()
}

fn records(words: bool) -> Vec<Vec<F>> {
    HINTS
        .into_iter()
        .rev()
        .enumerate()
        .flat_map(|(node, bytes)| {
            if !words {
                return vec![[
                    limbs(node as u64 + 1, 3),
                    limbs(node as u64, 3),
                    limbs(bytes.len() as u64, 4),
                ]
                .concat()];
            }
            // Every buffer includes a final padded word, including empty and aligned buffers.
            (0..=bytes.len() / 8)
                .map(|index| {
                    let mut padded = [0_u8; 8];
                    let remaining = &bytes[index * 8..];
                    let count = remaining.len().min(8);
                    padded[..count].copy_from_slice(&remaining[..count]);
                    [
                        limbs(node as u64 + 1, 3),
                        limbs(index as u64, 3),
                        limbs(u64::from_le_bytes(padded), 4),
                        vec![F::from_bool(index == bytes.len() / 8)],
                    ]
                    .concat()
                })
                .collect()
        })
        .collect()
}

fn reference() -> Value {
    serde_json::from_str(include_str!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/hint_sources.reference.json"
    )))
    .unwrap()
}

fn check_fixed<P: GeneratedAirSpec>(words: bool, empty: bool) {
    let width = if words { 11 } else { 10 };
    let source = if empty { vec![] } else { records(words) };
    let fixed = fixed_trace::<P>(0);
    assert_eq!(fixed.width(), width + 1);
    assert_eq!(fixed.height(), source.len().max(1).next_power_of_two());
    for (index, row) in fixed.values.chunks(width + 1).enumerate() {
        let expected = source
            .get(index)
            .map(|record| [record.clone(), vec![F::ONE]].concat())
            .unwrap_or(vec![F::ZERO; width + 1]);
        assert_eq!(row, expected, "physical row {index}");
    }
}

#[test]
fn fixed_rows_match_literal_bytes_tail_links_lengths_and_padding() {
    check_fixed::<nodes::Ensemble>(false, false);
    check_fixed::<words::Ensemble>(true, false);
    check_fixed::<nodes_empty::Ensemble>(false, true);
    check_fixed::<words_empty::Ensemble>(true, true);
    check_fixed::<nodes_unused::Ensemble>(false, false);
    check_fixed::<words_unused::Ensemble>(true, false);
}

macro_rules! compare_cases {
    ($module:ident, $words:expr, $empty:expr) => {
        for case in reference()[stringify!($module)].as_array().unwrap() {
            let public: Vec<F> = case["publicInput"]
                .as_array()
                .unwrap()
                .iter()
                .map(|cell| F::from_u64(cell.as_u64().unwrap()))
                .collect();
            let width = if $words { 11 } else { 10 };
            assert_eq!(public.len() % width, 0);
            let allowed = if $empty { vec![] } else { records($words) };
            let expected = public
                .chunks(width)
                .all(|request| allowed.iter().any(|record| record == request));
            assert_eq!(
                expected,
                case["accepted"].as_bool().unwrap(),
                "{}",
                case["name"]
            );
            let generated = $module::generate::<F>(&public, &[], 1);
            assert_eq!(
                generated.is_ok(),
                case.get("witness").is_some(),
                "{}",
                case["name"]
            );
            match generated {
                Err(_) => assert!(!expected),
                Ok(witness) => {
                    assert_eq!(
                        physical_reference::<$module::Ensemble>(&public, &witness.tables),
                        case["witness"],
                        "{}",
                        case["name"]
                    );
                    // Check both sides' outcomes, including padding requests that can generate
                    // a row but must fail eligibility constraints in the actual backend.
                    let traces = witness.into_traces().unwrap();
                    let heights: Vec<usize> = traces.iter().map(Matrix::height).collect();
                    let statement = $module::Statement::<F>::new(&heights, 1).unwrap();
                    let mut key = EnsembleKey::new(config(), 1).unwrap();
                    let check = || {
                        let proof = key.prove(&statement, traces, &public).unwrap();
                        key.verify(&statement, &proof, &public).is_ok()
                    };
                    if expected {
                        assert!(check());
                    } else {
                        assert_backend_rejection(|| !check());
                    }
                }
            }
        }
    };
}

#[test]
fn generation_acceptance_and_complete_ledgers_match_lean_and_source_membership() {
    compare_cases!(nodes, false, false);
    compare_cases!(words, true, false);
    compare_cases!(nodes_empty, false, true);
    compare_cases!(words_empty, true, true);
}

#[test]
fn unused_inventories_keep_every_physical_zero_count() {
    compare_cases!(nodes_unused, false, false);
    compare_cases!(words_unused, true, false);
    for (tables, width, height) in [
        (
            nodes_unused::generate::<F>(&[], &[], 1).unwrap().tables,
            12,
            4,
        ),
        (
            words_unused::generate::<F>(&[], &[], 1).unwrap().tables,
            13,
            8,
        ),
    ] {
        assert_eq!(tables.len(), 1);
        assert_eq!(tables[0].len(), height);
        assert!(tables[0]
            .iter()
            .all(|row| row.len() == width && row[width - 1] == F::ZERO));
    }
}

macro_rules! backend_mutations {
    ($module:ident, $words:expr) => {{
        let allowed = records($words);
        let request = allowed.last().unwrap();
        let public = [request.clone(), request.clone()].concat();
        let witness = $module::generate::<F>(&public, &[], 1).unwrap();
        let width = request.len();
        let height = allowed.len().next_power_of_two();
        assert_eq!(witness.tables[0].len(), height);
        for (index, row) in witness.tables[0].iter().enumerate() {
            assert_eq!(
                row[width + 1],
                if index == allowed.len() - 1 {
                    F::TWO
                } else {
                    F::ZERO
                }
            );
        }
        let traces = witness.into_traces().unwrap();
        // All payload and eligibility cells are verifier-fixed, leaving only counts in the trace.
        assert_eq!(
            $module::Ensemble::FIXED_COLUMNS,
            &[(0..width + 1).collect::<Vec<_>>().as_slice()]
        );
        assert_eq!((traces[0].width(), traces[0].height()), (1, height));
        let statement = $module::Statement::<F>::new(&[height], 1).unwrap();
        assert!($module::Statement::<F>::new(&[height / 2], 1).is_err());
        assert!($module::Statement::<F>::new(&[height * 2], 1).is_err());
        let mut key = EnsembleKey::new(config(), 1).unwrap();
        let proof = key.prove(&statement, traces.clone(), &public).unwrap();
        key.verify(&statement, &proof, &public).unwrap();
        for column in 0..width {
            let mut forged = public.clone();
            forged[column] += F::ONE;
            assert!($module::generate::<F>(&forged, &[], 1).is_err());
            assert!(key.verify(&statement, &proof, &forged).is_err());
        }
        // Every count matters, including unused real rows and every ineligible padding row.
        for row in 0..height {
            let mut forged = traces.clone();
            forged[0].values[row] += F::ONE;
            assert_backend_rejection(|| {
                let mut key = EnsembleKey::new(config(), 1).unwrap();
                let proof = key.prove(&statement, forged, &public).unwrap();
                key.verify(&statement, &proof, &public).is_err()
            });
        }
    }};
}

#[test]
fn node_backend_binds_all_public_fields_counts_and_fixed_height() {
    backend_mutations!(nodes, false);
}

#[test]
fn word_backend_binds_all_public_fields_counts_and_fixed_height() {
    backend_mutations!(words, true);
}

#[test]
fn outgoing_queue_binds_popped_prefix_padding_and_private_frontier() {
    // Source node 4 has been popped. The final queue starts at node 3 and still
    // has the original allocation frontier. Its aligned first buffer needs two words.
    let target: [&[u8]; 3] = [&[1, 2, 3, 4, 5, 6, 7, 8], &[], &[9]];
    let public = [vec![F::ZERO, F::from_u64(128)], limbs(3, 3), limbs(4, 3)].concat();
    let mut private = Vec::new();
    let mut expected = Vec::new();
    for (n, bytes) in target.iter().enumerate() {
        let node = (target.len() - n) as u64;
        for index in 0..=bytes.len() / 8 {
            let ordinal = expected.len() as u64;
            let mut padded = [0_u8; 8];
            let chunk = &bytes[8 * index..];
            let used = chunk.len().min(8);
            padded[..used].copy_from_slice(&chunk[..used]);
            let shape = [
                vec![
                    F::ONE,
                    F::from_bool(index == 0),
                    F::from_bool(index == bytes.len() / 8),
                ],
                limbs(ordinal, 3),
                limbs(ordinal + 1, 3),
                limbs(index as u64, 3),
                limbs(bytes.len() as u64, 4),
                limbs(u64::from_le_bytes(padded), 4),
            ]
            .concat();
            let pointers = [limbs(node, 3), limbs(node - 1, 3)].concat();
            private.extend_from_slice(&pointers);
            expected.push([shape, pointers, vec![F::ONE]].concat());
        }
    }
    private.extend_from_slice(&public);
    let witness = target_suffix::generate::<F>(&public, &private, 1).unwrap();
    assert_eq!(witness.tables[2], expected);
    let seal = &witness.tables[3];
    assert_eq!(seal.len(), 1);
    assert_eq!(seal[0].len(), 30);
    let input = [vec![F::ONE], public.clone(), vec![F::ONE]].concat();
    assert_eq!(&seal[0][..input.len()], input.as_slice());
    let traces = witness.into_traces().unwrap();
    let heights: Vec<_> = traces.iter().map(Matrix::height).collect();
    assert_eq!(heights, vec![4, 8, 4, 1]);
    let statement = target_suffix::Statement::<F>::new(&heights, 1).unwrap();
    let mut key = EnsembleKey::new(config(), 1).unwrap();
    let proof = key.prove(&statement, traces.clone(), &public).unwrap();
    key.verify(&statement, &proof, &public).unwrap();

    // Both state endpoints agree on frontier five. The source has four incoming
    // nodes and this fixture allows zero new allocations.
    let mut above_limit = public.clone();
    above_limit[5] = F::from_u64(5);
    let mut claimed = private.clone();
    let final_state = claimed.len() - above_limit.len();
    claimed[final_state..].copy_from_slice(&above_limit);
    let over = target_suffix::generate::<F>(&above_limit, &claimed, 1).unwrap();
    let over = over.into_traces().unwrap();
    assert_backend_rejection(|| {
        let proof = key.prove(&statement, over, &above_limit).unwrap();
        key.verify(&statement, &proof, &above_limit).is_err()
    });

    // Forge a valid-looking tail on the mandatory padding word and a frontier at the seal.
    for (table, row, column) in [(2, 1, 3), (3, 0, 5)] {
        let mut forged = traces.clone();
        let width = forged[table].width();
        forged[table].values[row * width + column] += F::ONE;
        assert_backend_rejection(|| {
            let proof = key.prove(&statement, forged, &public).unwrap();
            key.verify(&statement, &proof, &public).is_err()
        });
    }
}
