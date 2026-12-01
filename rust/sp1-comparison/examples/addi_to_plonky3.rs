//! Complete one emitted ADDI row, then prove the full mixed execution that contains it.
#[allow(dead_code)]
#[path = "../tests/support/assembly.rs"]
mod assembly;
#[allow(dead_code)]
#[path = "../tests/support/backend.rs"]
mod backend;
#[path = "../tests/support/fixture.rs"]
mod fixture;

use clean_backend::{
    witness_generation::{Program, WitnessData},
    EnsembleKey, GeneratedAirSpec, GeneratedEnsemble,
};
use fixture::fixture;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_koala_bear::KoalaBear as F;
use p3_matrix::Matrix;

fixture!(mixed, installed_complete_payload);
use mixed::{component_8 as addi, Ensemble};

fn main() {
    let reference = mixed::reference();
    let header = assembly::fields(&reference["publicInput"]);
    let tables = assembly::witness_tables(&reference["witness"]);

    // The first active ADDI row in Lean's trace supplies 26 input cells.
    let row = &tables[8][0];
    let input = &row[..addi::INPUT_WIDTH];
    let empty = WitnessData::from_entries(vec![]);
    let completed = Ensemble::complete_row(8, input, &empty, &empty).unwrap();
    assert_eq!(&completed, row);
    assert_eq!(completed[0], F::ONE); // active instruction
    let result = &completed[addi::INPUT_WIDTH..];
    assert_eq!(result, [F::from_u64(241), F::ZERO, F::ZERO, F::ZERO]);
    let constraints = addi::constraints(&completed);
    assert!(constraints.iter().all(|value| *value == F::ZERO));
    let interactions = addi::interactions(&completed);
    println!(
        "{}: {} input cells -> {} row cells; {} + {} -> {:?} (16-bit limbs)",
        addi::NAME,
        input.len(),
        completed.len(),
        input[16].as_canonical_u64(),
        input[22].as_canonical_u64(),
        result
            .iter()
            .map(PrimeField64::as_canonical_u64)
            .collect::<Vec<_>>()
    );
    println!(
        "ADDI row: {} zero constraint evaluations, {} interaction occurrences",
        constraints.len(),
        interactions.len()
    );

    // Prove the committed columns of every table, including the providers for these interactions.
    let traces = assembly::committed_traces::<Ensemble>(&tables);
    let heights: Vec<_> = traces.iter().map(Matrix::height).collect();
    assert_eq!(header.len(), <Ensemble as GeneratedAirSpec>::PUBLIC_VALUES);
    let statement = GeneratedEnsemble::<F, Ensemble>::new(&heights, 1).unwrap();
    let mut prover_key = EnsembleKey::new(backend::config_with_log_blowup(4), 1).unwrap();
    let proof = prover_key.prove(&statement, traces, &header).unwrap();

    // Construct the verifier key from the generated ensemble and configuration alone.
    let verifier_key = EnsembleKey::new(backend::config_with_log_blowup(4), 1).unwrap();
    verifier_key.verify(&statement, &proof, &header).unwrap();
    println!(
        "Plonky3 verified: {} tables, {} rows, {} public header cells",
        heights.len(),
        heights.iter().sum::<usize>(),
        header.len()
    );

    // The header stores the outgoing PC in three limbs; cell 11 is the low limb.
    let mut changed_header = header;
    changed_header[11] += F::from_u64(4);
    assert!(verifier_key
        .verify(&statement, &proof, &changed_header)
        .is_err());
    println!("Same proof with final PC advanced by 4: rejected");
}
