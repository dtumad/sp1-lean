extern crate alloc;

#[allow(dead_code)]
#[path = "support/assembly.rs"]
mod assembly;
#[allow(dead_code)]
#[path = "support/backend.rs"]
mod backend;
#[path = "support/fixture.rs"]
mod fixture;

use assembly::{fields, physical_balance};
use clean_backend::{
    witness_generation::{Program, WitnessData},
    GeneratedAirSpec,
};
use fixture::fixture;
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear as F;
use p3_matrix::dense::RowMajorMatrix;

fixture!(mixed, installed_complete_payload);
fixture!(empty, installed_complete_payload_empty);

// Fixed columns are provided by the verifier. These are the independently generated
// native witness's remaining columns, in the order of the emitted committed trace.
fn committed_traces<P: GeneratedAirSpec>(tables: &[Vec<Vec<F>>]) -> Vec<RowMajorMatrix<F>> {
    tables
        .iter()
        .enumerate()
        .map(|(component, rows)| {
            let values = rows
                .iter()
                .flat_map(|row| {
                    row.iter().enumerate().filter_map(|(column, value)| {
                        (!P::FIXED_COLUMNS[component].contains(&column)).then_some(*value)
                    })
                })
                .collect();
            RowMajorMatrix::new(values, P::WIDTHS[component])
        })
        .collect()
}

fn check<P: Program<F> + GeneratedAirSpec>(reference: &serde_json::Value, suffix: &[usize]) {
    let public = fields(&reference["publicInput"]);
    let expected = &reference["witness"];
    let mut tables: Vec<Vec<Vec<F>>> = expected["tables"]
        .as_array()
        .unwrap()
        .iter()
        .map(|table| table.as_array().unwrap().iter().map(fields).collect())
        .collect();
    let inventory: serde_json::Value =
        serde_json::from_str(include_str!("../inventory/coverage.json")).unwrap();
    let reviewed: Vec<_> = inventory["native"]
        .as_array()
        .unwrap()
        .iter()
        .map(|slot| slot["name"].as_str().unwrap())
        .collect();
    assert_eq!(P::COMPONENT_NAMES, reviewed.as_slice());
    assert_eq!(P::COMPONENTS, 130);
    assert_eq!(P::PROVER_INPUTS, 0);
    assert!(P::HINT_TABLES.is_empty());
    assert_eq!(tables.len(), 130);
    assert_eq!(
        tables[125..].iter().map(Vec::len).collect::<Vec<_>>(),
        suffix
    );

    for (component, rows) in tables.iter().enumerate() {
        let height = <P as GeneratedAirSpec>::FIXED_HEIGHTS[component];
        if height > 0 {
            assert_eq!(rows.len(), height);
        }
        for (position, row) in rows.iter().enumerate() {
            assert_eq!(row.len(), P::ROW_WIDTHS[component]);
            assert!(<P as GeneratedAirSpec>::constraints(component, row)
                .iter()
                .all(|&value| value == F::ZERO));
            let fixed: Vec<_> = <P as GeneratedAirSpec>::FIXED_COLUMNS[component]
                .iter()
                .map(|&column| row[column])
                .collect();
            assert_eq!(
                fixed,
                <P as GeneratedAirSpec>::fixed_row::<F>(component, position as u64)
            );
        }
    }

    // Compare every actual signed occurrence, including verifier and padding entries.
    assert_eq!(
        backend::physical_reference::<P>(&public, &tables),
        *expected
    );
    assert!(physical_balance::<P>(&public, &tables));
    assembly::accept_traces::<P>(&public, committed_traces::<P>(&tables));

    // The private terminal clock can change to another well-formed rank. Its original
    // predecessor still names the authentic last contributing retirement.
    let data = WitnessData::from_entries(vec![]);
    let rank = &tables[129][0][..3];
    assert_eq!(&P::initial_row(129, 0, &data)[..3], &[F::ZERO; 3]);
    let rank_hint = WitnessData::from_entries(vec![(P::COMPONENT_NAMES[129], vec![rank.to_vec()])]);
    assert_eq!(&P::initial_row(129, 0, &rank_hint)[..3], rank);
    let mut endpoint = tables[129][0][..4].to_vec();
    endpoint[0] += F::ONE;
    tables[129][0] = P::complete_row(129, &endpoint, &data, &data).unwrap();
    assert!(<P as GeneratedAirSpec>::constraints(129, &tables[129][0])
        .iter()
        .all(|&value| value == F::ZERO));
    assert!(!physical_balance::<P>(&public, &tables));
    assembly::reject_traces::<P>(&public, committed_traces::<P>(&tables));
}

#[test]
fn mixed_native_compiler_rows_satisfy_all_emitted_airs_and_original_ledgers() {
    check::<mixed::Ensemble>(&mixed::reference(), &[1, 4, 8, 4, 1]);
}

#[test]
fn empty_native_compiler_rows_close_only_the_zero_rank_payload_endpoint() {
    check::<empty::Ensemble>(&empty::reference(), &[0, 0, 0, 0, 1]);
}

#[test]
#[should_panic(expected = "ecrecover should have length 65")]
fn released_default_hook_rejects_the_supplied_policy_request() {
    use sp1_core_executor::{hook_ecrecover, HookEnv};
    use sp1_primitives::consts::fd::FD_ECRECOVER_HOOK;

    let reference = mixed::reference();
    let interactions = reference["witness"]["interactions"].as_array().unwrap();
    let pushed = |channel: &str| {
        interactions
            .iter()
            .filter(|entry| {
                entry["channel"] == channel
                    && entry["direction"] == "push"
                    && entry["multiplicity"] != 0
            })
            .map(|entry| entry["message"].as_array().unwrap())
            .collect::<Vec<_>>()
    };
    // The descriptor follows three clock limbs. The complete word is [fd, 0, 0, 0].
    let descriptor = serde_json::json!([FD_ECRECOVER_HOOK, 0, 0, 0]);
    assert!(pushed("sp1.native.write_effect_request")
        .iter()
        .any(|header| header[3..7] == descriptor.as_array().unwrap()[..]));
    // Stream tag 3 identifies an authenticated hook request. Its extent precedes eight lanes.
    let blocks = pushed("sp1.native.write_stream_blocks");
    let requests: Vec<_> = blocks.iter().filter(|block| block[0] == 3).collect();
    let [request] = requests[..] else {
        panic!("expected one request block")
    };
    let used = usize::try_from(request[10].as_u64().unwrap()).unwrap();
    let bytes: Vec<_> = request[11..11 + used]
        .iter()
        .map(|lane| u8::try_from(lane.as_u64().unwrap()).unwrap())
        .collect();
    assert_eq!(bytes, [9, 7]);
    let _ = hook_ecrecover(HookEnv {}, &bytes);
}
