//! Compare two in-place supervisor calls with the complete Lean memory result.
extern crate alloc;
#[allow(dead_code)]
#[path = "support/export.rs"]
mod export_support;
#[path = "support/syscall.rs"]
mod syscall_support;
use syscall_support::normalize_supervisor_syscalls;
#[allow(dead_code, unused_imports, unused_variables, unused_parens)]
mod generated {
    include!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/keccak_controller.rs"
    ));
}

#[allow(dead_code, unused_imports, unused_variables, unused_parens)]
mod protected {
    include!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/keccak_protected_controller.rs"
    ));
}

use clean_backend::witness_generation::{Direction, Interaction};
use export_support::{Ledger, Sp1Evaluation};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_koala_bear::KoalaBear as F;
use slop_air::Air;
use slop_algebra::{AbstractField, PrimeField64 as StockField};
use slop_matrix::Matrix;
use sp1_core_executor::ExecutionRecord;
use sp1_core_machine::{
    syscall::instructions::SyscallInstrsChip,
    syscall::precompiles::keccak256::{KeccakPermuteChip, KeccakPermuteControlChip},
    SupervisorMode,
};
use sp1_hypercube::air::{MachineAir, SP1_PROOF_NUM_PV_ELTS};
use sp1_primitives::SP1Field as S;

#[path = "support/execution.rs"]
mod execution;

use sp1_core_executor::{events::PrecompileEvent, Instruction, Opcode, Program, SyscallCode};
use sp1_primitives::consts::STACK_TOP;

fn ledger(messages: Vec<Interaction<F>>) -> Ledger {
    messages
        .into_iter()
        .map(|m| {
            (
                m.channel.to_owned(),
                m.signed_multiplicity().as_canonical_u64(),
                m.message
                    .iter()
                    .map(PrimeField64::as_canonical_u64)
                    .collect(),
            )
        })
        .collect()
}

fn check_write_permissions(stock: &[S], address: Option<u64>) {
    let row: Vec<_> = stock
        .iter()
        .map(|x| F::from_u64(x.as_canonical_u64()))
        .collect();
    assert_eq!(
        protected::component_0::constraints(&row),
        generated::component_0::constraints(&row)
    );
    let (queries, others): (Vec<_>, Vec<_>) = protected::component_0::interactions(&row)
        .into_iter()
        .partition(|msg| msg.channel == "SP1WritePermission");
    assert_eq!(
        ledger(others),
        ledger(generated::component_0::interactions(&row))
    );
    assert_eq!(queries.len(), 200);
    for (i, query) in queries.iter().enumerate() {
        assert!(matches!(query.direction, Direction::Pull));
        assert_eq!(
            query.multiplicity,
            if address.is_some() { F::ONE } else { F::ZERO }
        );
        if let Some(ptr) = address {
            let byte = ptr + i as u64;
            assert_eq!(
                query.message,
                [
                    F::from_u64(byte & 65535),
                    F::from_u64((byte >> 16) & 65535),
                    F::from_u64(byte >> 32)
                ]
            );
        }
    }
}

fn compare_row(stock: &[S]) -> bool {
    let chip = KeccakPermuteControlChip::<SupervisorMode>::new();
    let mut eval = Sp1Evaluation {
        row: stock.to_vec(),
        preprocessed: vec![],
        constraints: vec![],
        ledger: vec![],
        public: vec![S::zero(); SP1_PROOF_NUM_PV_ELTS],
    };
    chip.eval(&mut eval);
    normalize_supervisor_syscalls(&mut eval.ledger);
    let row = stock
        .iter()
        .map(|x| F::from_u64(x.as_canonical_u64()))
        .collect::<Vec<_>>();
    let mut messages = ledger(generated::component_0::interactions(&row));
    messages.sort();
    eval.ledger.sort();
    assert_eq!(messages, eval.ledger);
    let ok = generated::component_0::constraints(&row)
        .iter()
        .all(|c| *c == F::ZERO);
    assert_eq!(ok, eval.constraints.iter().all(|c| *c == S::zero()));
    ok
}

#[test]
fn consecutive_calls_match_each_lane_and_memory_record() {
    let expected: [[u64; 25]; 2] = serde_json::from_str(include_str!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/keccak.reference.json"
    )))
    .unwrap();
    let code = SyscallCode::KECCAK_PERMUTE;
    let address = 70000;
    let mut program = Vec::new();
    execution::syscall(&mut program, code, address, 0);
    let pc = STACK_TOP + 4 * (program.len() as u64 - 1);
    program.push(Instruction::new(Opcode::ECALL, 5, 10, 11, false, false));
    program.push(Instruction::new(Opcode::LD, 2, 10, 0, false, true));
    execution::syscall(&mut program, SyscallCode::HALT, 0, 0);
    let (executor, shards) = execution::run(Program::new(program, STACK_TOP, STACK_TOP), &[]);
    let native_rows: Vec<Vec<u64>> = serde_json::from_str(include_str!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/keccak_controller.reference.json"
    )))
    .unwrap();
    let chip = KeccakPermuteControlChip::<SupervisorMode>::new();
    let cpu_rows: Vec<Vec<u64>> = serde_json::from_str(include_str!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/keccak_cpu.reference.json"
    )))
    .unwrap();
    let mut cpu = cpu_rows.iter();
    let round_rows: Vec<Vec<u64>> = serde_json::from_str(include_str!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/keccak_rounds.reference.json"
    )))
    .unwrap();
    let mut rounds = round_rows.iter();
    let mut live = 0;
    for shard in &shards {
        if shard
            .syscall_events
            .iter()
            .any(|(e, _)| e.syscall_code == code)
        {
            let trace: slop_matrix::dense::RowMajorMatrix<S> =
                SyscallInstrsChip::<SupervisorMode>::default()
                    .generate_trace(shard, &mut ExecutionRecord::default());
            for (i, (event, _)) in shard.syscall_events.iter().enumerate() {
                if event.syscall_code == code {
                    let cells = trace
                        .row_slice(i)
                        .iter()
                        .map(StockField::as_canonical_u64)
                        .collect::<Vec<_>>();
                    assert_eq!(cells, *cpu.next().expect("missing compiled CPU row"));
                }
            }
        }
        let count = shard.get_precompile_events(code).len();
        let permutation: slop_matrix::dense::RowMajorMatrix<S> =
            KeccakPermuteChip.generate_trace(shard, &mut ExecutionRecord::default());
        for row in permutation
            .values
            .chunks(permutation.width())
            .take(24 * count)
        {
            assert_eq!(
                row.iter()
                    .map(StockField::as_canonical_u64)
                    .collect::<Vec<_>>(),
                *rounds.next().expect("missing native permutation row")
            );
        }
        let trace: slop_matrix::dense::RowMajorMatrix<S> =
            chip.generate_trace(shard, &mut ExecutionRecord::default());
        assert_eq!(trace.width(), generated::component_0::WIDTH);
        for (i, row) in trace.values.chunks(trace.width()).enumerate() {
            assert!(compare_row(row));
            check_write_permissions(row, (i < count).then_some(address));
            if i < count {
                assert_eq!(
                    row.iter()
                        .map(StockField::as_canonical_u64)
                        .collect::<Vec<_>>(),
                    native_rows[live]
                );
                live += 1;
                // Modify every physical cell. Some changes affect only a bus payload.
                for col in 0..row.len() {
                    let mut changed = row.to_vec();
                    changed[col] += S::one();
                    compare_row(&changed);
                }
            }
        }
    }
    assert_eq!(cpu_rows.len(), 2);
    assert!(cpu.next().is_none());
    assert_eq!(live, 2);
    assert_eq!(round_rows.len(), 48);
    assert!(rounds.next().is_none());
    let events = shards
        .iter()
        .flat_map(|s| s.get_precompile_events(code))
        .collect::<Vec<_>>();
    assert_eq!(events.len(), 2);
    for (round, (instruction, event)) in events.iter().enumerate() {
        let PrecompileEvent::KeccakPermute(event) = event else {
            panic!("unexpected event")
        };
        let prev = if round == 0 { [0; 25] } else { expected[0] };
        assert_eq!(
            (instruction.pc, instruction.next_pc),
            (pc + 4 * round as u64, pc + 4 * round as u64 + 4)
        );
        assert_eq!(
            (instruction.syscall_code, instruction.syscall_id),
            (code, 9)
        );
        assert_eq!((instruction.arg1, instruction.arg2), (address, 0));
        assert!(instruction.should_send);
        assert_eq!(event.clk, instruction.clk);
        assert_eq!(event.clk, events[0].0.clk + round as u64 * 264);
        assert_eq!(event.state_addr, address);
        assert_eq!(event.pre_state, prev);
        assert_eq!(event.post_state, expected[round]);
        assert_eq!(
            (
                event.state_read_records.len(),
                event.state_write_records.len()
            ),
            (25, 25)
        );
        for (i, (read, write)) in event
            .state_read_records
            .iter()
            .zip(&event.state_write_records)
            .enumerate()
        {
            assert_eq!((read.timestamp, read.value), (event.clk, prev[i]));
            if round == 1 {
                assert_eq!(read.prev_timestamp, events[0].0.clk + 1);
            }
            assert_eq!(
                (write.prev_timestamp, write.timestamp),
                (event.clk, event.clk + 1)
            );
            assert_eq!(
                (write.prev_value, write.value),
                (prev[i], expected[round][i])
            );
        }
    }
    for (i, word) in expected[1].iter().enumerate() {
        assert_eq!(
            executor.get_memory_value(address + 8 * i as u64).value,
            *word
        );
    }
    assert_eq!(executor.registers()[2], expected[1][0]);
}
