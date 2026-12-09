//! Independent stock Core setup and BaseFold openings for the native ELF key tests.

use serde_json::{json, Value};
use slop_algebra::{AbstractField, PrimeField32};
use slop_basefold_prover::BasefoldProver;
use slop_merkle_tree::Poseidon2KoalaBear16Prover;
use slop_multilinear::Mle;
use sp1_core_executor::Program;
use sp1_core_machine::riscv::RiscvAir;
use sp1_hypercube::{
    prover::{CpuShardProver, SP1InnerPcsProver, SimpleProver},
    SP1InnerPcs, ShardVerifier,
};
use sp1_primitives::{fri_params::core_fri_config, SP1Field, SP1GlobalContext};
use std::sync::Arc;

fn words(digest: [SP1Field; 8]) -> [u32; 8] {
    digest.map(|x| x.as_canonical_u32())
}

/// `file` is the compiled public-output guest shared with the release executor regression.
pub fn reference(file: &[u8]) -> Value {
    let verifier =
        ShardVerifier::from_basefold_parameters(core_fri_config(), 21, 22, RiscvAir::machine());
    let basefold = BasefoldProver::<SP1GlobalContext, Poseidon2KoalaBear16Prover>::new(
        &verifier.jagged_pcs_verifier.pcs_verifier.basefold_verifier,
    );
    let cpu = CpuShardProver::<SP1GlobalContext, SP1InnerPcs, SP1InnerPcsProver, _>::new(
        verifier.clone(),
    );
    let prover = SimpleProver::new(verifier, cpu);
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap();

    // A complete small tree with more columns than the sponge rate. This uses exactly
    // the same encoder, leaf hash, parent compression and dimension hash as Core setup.
    let small = (0..11)
        .map(|column| {
            Mle::from(
                (0..8)
                    .map(|row| SP1Field::from_canonical_usize((column + 2) * (row + 3) + row * row))
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    let (small_root, _) = basefold.commit_mles(small).unwrap();

    let mut cases = Vec::new();
    for variant in ["guest", "data", "instruction"] {
        let mut elf = file.to_vec();
        match variant {
            "guest" => {}
            "data" => elf[368] ^= 1,
            "instruction" => elf[176..180].copy_from_slice(&0x13u32.to_le_bytes()),
            _ => unreachable!(),
        }
        let program = Program::from(&elf).unwrap();
        let (setup, vk) = runtime.block_on(prover.setup(Arc::new(program)));
        let fixed = &setup.pk.preprocessed_data;
        let jagged = &fixed.preprocessed_data;
        let mut case = json!({
            "variant": variant,
            "stacked": words(jagged.original_commitment),
            "commitment": words(vk.preprocessed_commit),
            "initial": vk.initial_global_cumulative_sum.0.x.0.into_iter().chain(vk.initial_global_cumulative_sum.0.y.0).map(|f| f.as_canonical_u32()).collect::<Vec<_>>(),
        });
        if variant != "data" {
            case["tables"] = json!(fixed.preprocessed_traces.keys().collect::<Vec<_>>());
            case["heights"] = json!(*jagged.row_counts);
            case["widths"] = json!(*jagged.column_counts);
            let rom = fixed.preprocessed_traces["Program"]
                .clone()
                .into_inner()
                .unwrap();
            case["program"] = json!(rom
                .guts()
                .as_slice()
                .chunks_exact(16)
                .map(|row| row
                    .iter()
                    .map(PrimeField32::as_canonical_u32)
                    .collect::<Vec<_>>())
                .collect::<Vec<_>>());
            let (stacked, encoded) = basefold
                .commit_mles(jagged.pcs_prover_data.interleaved_mles.clone())
                .unwrap();
            assert_eq!(stacked, jagged.original_commitment);
            let (layers, root, depth, width) = &encoded.tcs_prover_data;
            assert_eq!((*depth, *width), (23, 1));
            case["tree"] = json!(words(*root));
            let values = encoded.encoded_messages[0].data.as_slice();
            case["openings"] = json!([0, 1, 87123, (1 << 23) - 1].map(|index: usize| json!({
                "index": index,
                "value": values[index].as_canonical_u32(),
                "siblings": (0..*depth).map(|level| words(layers.digest_layers[level][(index >> level) ^ 1])).collect::<Vec<_>>()
            })));
        }
        cases.push(case);
    }
    json!({ "small": words(small_root), "cases": cases })
}
