//! Complete one ADDI row and prove the eight-call boot trace containing it.
extern crate alloc;

#[allow(dead_code)]
#[path = "../tests/support/assembly.rs"]
mod assembly;
#[allow(dead_code)]
#[path = "../tests/support/backend.rs"]
mod backend;
#[path = "../tests/support/fixture.rs"]
mod fixture;

use clean_backend::{
    witness_generation::{Direction, Program, WitnessData},
    EnsembleKey, GeneratedAirSpec, GeneratedEnsemble,
};
use fixture::fixture;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_koala_bear::KoalaBear as F;
use p3_matrix::Matrix;

fixture!(handlers, installed_complete_handlers);
use handlers::Ensemble;

fn main() {
    let inventory = assembly::reviewed_inventory::<Ensemble>();
    let reference = handlers::reference();
    let header = assembly::fields(&reference["publicInput"]);
    let tables = assembly::witness_tables(&reference["witness"]);

    // The guest loads the HINT_READ syscall number with addi x5, x0, 241.
    let slots = inventory["native"].as_array().unwrap();
    let addi = slots
        .iter()
        .position(|s| s["name"] == "sp1.native.addi")
        .unwrap();
    let pc = [0x2c, 1, 0].map(F::from_u64);
    let mut matches = tables[addi]
        .iter()
        .filter(|r| r[0] == F::ONE && r[4..7] == pc);
    let row = matches.next().expect("active ADDI at PC 0x1002c");
    assert!(matches.next().is_none());
    assert_eq!(row[7], F::from_u64(5));

    // Clean emits a row-completion program. Give it only the input prefix.
    let width = slots[addi]["inputWidth"].as_u64().unwrap() as usize;
    let input = &row[..width];
    let empty = WitnessData::from_entries(vec![]);
    let completed = Ensemble::complete_row(addi, input, &empty, &empty).unwrap();
    assert_eq!(&completed, row);
    let limbs = [241, 0, 0, 0].map(F::from_u64);
    assert_eq!(input[16..20], [F::ZERO; 4]);
    assert_eq!(input[22..26], limbs);
    assert_eq!(completed[width..], limbs);
    let constraints = <Ensemble as GeneratedAirSpec>::constraints(addi, &completed);
    assert!(constraints.iter().all(|v| *v == F::ZERO));
    println!(
        "0x1002c  addi x5, x0, 241  ({} input cells, {} row cells)  x5 = {:?}",
        input.len(),
        completed.len(),
        completed[width..]
            .iter()
            .map(PrimeField64::as_canonical_u64)
            .collect::<Vec<_>>()
    );

    // The CPU state advances by eight ticks and four bytes.
    let edges = <Ensemble as Program<F>>::interactions(addi, &completed);
    let mut state = edges.iter().filter(|e| e.channel == "SP1State");
    for (direction, msg) in [
        (Direction::Pull, [0, 841, 44, 1, 0]),
        (Direction::Push, [0, 849, 48, 1, 0]),
    ] {
        let edge = state.next().unwrap();
        assert_eq!(edge.direction, direction);
        assert_eq!(edge.multiplicity, F::ONE);
        assert_eq!(edge.message, msg.map(F::from_u64));
        let cells: Vec<_> = edge
            .message
            .iter()
            .map(PrimeField64::as_canonical_u64)
            .collect();
        println!("SP1State {direction:?} {cells:?}");
    }
    assert!(state.next().is_none());
    assert!(assembly::physical_balance::<Ensemble>(&header, &tables));
    println!(
        "{} zero constraint evaluations, {} interactions on this row, all channels balanced",
        constraints.len(),
        edges.len()
    );

    // Check the verifier-fixed cells, then commit the other columns of every table.
    let traces = assembly::committed_traces::<Ensemble>(&tables);
    let heights: Vec<_> = traces.iter().map(Matrix::height).collect();
    assert_eq!(header.len(), <Ensemble as GeneratedAirSpec>::PUBLIC_VALUES);
    let statement = GeneratedEnsemble::<F, Ensemble>::new(&heights, 1).unwrap();
    let mut prover_key = EnsembleKey::new(backend::config_with_log_blowup(4), 1).unwrap();
    let proof = prover_key.prove(&statement, traces, &header).unwrap();

    let verifier_key = EnsembleKey::new(backend::config_with_log_blowup(4), 1).unwrap();
    verifier_key.verify(&statement, &proof, &header).unwrap();
    println!(
        "Plonky3 verified {} tables, {} rows and {} public header cells",
        heights.len(),
        heights.iter().sum::<usize>(),
        header.len()
    );

    let layout = inventory["publicLayout"].as_array().unwrap();
    assert_eq!(layout.len(), header.len());
    let low_pc = layout.iter().position(|cell| cell == "final_pc0").unwrap();
    let mut changed_header = header;
    changed_header[low_pc] += F::from_u64(4);
    assert!(verifier_key
        .verify(&statement, &proof, &changed_header)
        .is_err());
    println!("Same proof with final PC advanced by 4 rejected");
}
