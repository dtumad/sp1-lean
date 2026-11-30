//! Native control/commit effects versus released execution, with independent Byte membership.
//! These components use per-call receipts; shard-public AIR equivalence is tested separately.

extern crate alloc;

#[path = "support/execution.rs"]
mod execution;
#[path = "support/export.rs"]
mod export_support;

use clean_backend::witness_generation::Program;
use clean_backend::GeneratedAirSpec;
use export_support::{complete_row, has_open_bus, Ledger, Sp1Evaluation};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_koala_bear::KoalaBear as F;
use serde::Deserialize;
use slop_air::Air;
use slop_algebra::{AbstractField, PrimeField64 as Sp1PrimeField64};
use slop_matrix::Matrix;
use sp1_core_executor::{
    events::MemoryRecordEnum, Instruction, Opcode, Program as Sp1Program, SyscallCode,
};
use sp1_core_machine::{bytes::ByteChip, operations::LtOperationUnsigned, range::RangeChip};
use sp1_hypercube::air::{MachineAir, SP1_PROOF_NUM_PV_ELTS};
use sp1_primitives::SP1Field as S;
use std::{collections::HashSet, sync::OnceLock};

macro_rules! exported {
    ($module:ident, $file:literal) => {
        #[allow(dead_code, unused_imports, unused_variables, unused_parens)]
        mod $module {
            include!(concat!(env!("CLEAN_ENSEMBLE_EXPORT_DIR"), "/", $file));
        }
    };
}
exported!(write_packet, "write_packet.rs");
exported!(write_route, "write_route.rs");
exported!(write_octets, "write_octets.rs");
exported!(write_quiet_opening, "write_quiet_opening.rs");
exported!(halt, "host_halt.rs");
exported!(enter, "host_enter.rs");
exported!(verify, "host_verify.rs");
exported!(enter_or_verify, "host_enter_or_verify.rs");
exported!(commit_0, "host_commit_0.rs");
exported!(commit_1, "host_commit_1.rs");
exported!(commit_2, "host_commit_2.rs");
exported!(commit_3, "host_commit_3.rs");
exported!(commit_4, "host_commit_4.rs");
exported!(commit_5, "host_commit_5.rs");
exported!(commit_6, "host_commit_6.rs");
exported!(commit_7, "host_commit_7.rs");
exported!(deferred_0, "host_deferred_0.rs");
exported!(deferred_1, "host_deferred_1.rs");
exported!(deferred_2, "host_deferred_2.rs");
exported!(deferred_3, "host_deferred_3.rs");
exported!(deferred_4, "host_deferred_4.rs");
exported!(deferred_5, "host_deferred_5.rs");
exported!(deferred_6, "host_deferred_6.rs");
exported!(deferred_7, "host_deferred_7.rs");
exported!(commit_terminal, "host_commit_terminal.rs");
exported!(deferred_terminal, "host_deferred_terminal.rs");
exported!(hint_length_empty, "host_hint_length_empty.rs");
exported!(hint_length, "host_hint_length.rs");
exported!(hint_read, "host_hint_read.rs");

struct Handler {
    input_width: usize,
    width: usize,
    row: fn(&[F]) -> Vec<F>,
    constraints_hold: fn(&[F]) -> bool,
    ledger: fn(&[F]) -> Ledger,
    has_open_bus: fn(&[F]) -> bool,
}

fn handler<P: Program<F> + GeneratedAirSpec>() -> Handler {
    assert_eq!(<P as Program<F>>::COMPONENTS, 1);
    Handler {
        input_width: <P as Program<F>>::PROVER_INPUTS,
        width: P::WIDTHS[0],
        row: |input| complete_row::<P>(input).unwrap(),
        constraints_hold: |row| P::constraints::<F>(0, row).iter().all(|x| *x == F::ZERO),
        ledger: |row| {
            <P as Program<F>>::interactions(0, row)
                .into_iter()
                .map(|entry| {
                    (
                        entry.channel.to_owned(),
                        entry.signed_multiplicity().as_canonical_u64(),
                        entry
                            .message
                            .iter()
                            .map(PrimeField64::as_canonical_u64)
                            .collect(),
                    )
                })
                .collect()
        },
        has_open_bus: has_open_bus::<P>,
    }
}

// Independent encoding of one slot in the native weighted public-query schema.
fn public_query(base: u64, stride: u64, slot: usize, value: u64) -> Vec<F> {
    assert!(slot < 8);
    let mut result = fields(&[base, stride]);
    result.extend((0..8).map(|index| F::from_u64(u64::from(index == slot))));
    result.push(F::from_u64(value));
    result
}

fn handlers() -> Vec<Handler> {
    vec![
        handler::<halt::Ensemble>(),
        handler::<enter::Ensemble>(),
        handler::<commit_0::Ensemble>(),
        handler::<commit_1::Ensemble>(),
        handler::<commit_2::Ensemble>(),
        handler::<commit_3::Ensemble>(),
        handler::<commit_4::Ensemble>(),
        handler::<commit_5::Ensemble>(),
        handler::<commit_6::Ensemble>(),
        handler::<commit_7::Ensemble>(),
        handler::<deferred_0::Ensemble>(),
        handler::<deferred_1::Ensemble>(),
        handler::<deferred_2::Ensemble>(),
        handler::<deferred_3::Ensemble>(),
        handler::<deferred_4::Ensemble>(),
        handler::<deferred_5::Ensemble>(),
        handler::<deferred_6::Ensemble>(),
        handler::<deferred_7::Ensemble>(),
        handler::<commit_terminal::Ensemble>(),
        handler::<deferred_terminal::Ensemble>(),
    ]
}

fn source_membership<C: MachineAir<S, Program = Sp1Program> + Air<Sp1Evaluation>>(
    chip: C,
    width: usize,
) -> HashSet<Vec<u64>> {
    let fixed = chip
        .generate_preprocessed_trace(&Sp1Program::default())
        .unwrap();
    fixed
        .values
        .chunks(fixed.width())
        .flat_map(|row| {
            let mut evaluator = Sp1Evaluation {
                row: vec![S::one(); width],
                preprocessed: row.to_vec(),
                constraints: vec![],
                ledger: vec![],
                public: vec![S::zero(); SP1_PROOF_NUM_PV_ELTS],
            };
            chip.eval(&mut evaluator);
            assert!(evaluator.constraints.iter().all(|x| *x == S::zero()));
            evaluator
                .ledger
                .into_iter()
                .map(|(channel, mult, message)| {
                    assert_eq!(channel, "SP1Byte");
                    assert_eq!(mult, 1);
                    message
                })
        })
        .collect()
}

// This set is only a membership predicate. The actual ledger comparisons keep every occurrence
// and multiplicity; no physical inventory is reconstructed from the deduplicated set.
fn byte_membership() -> &'static HashSet<Vec<u64>> {
    static MEMBERS: OnceLock<HashSet<Vec<u64>>> = OnceLock::new();
    MEMBERS.get_or_init(|| {
        let mut members = source_membership(ByteChip::<S>::default(), 6);
        members.extend(source_membership(RangeChip::<S>::default(), 1));
        members
    })
}

impl Handler {
    fn valid(&self, row: &[F]) -> bool {
        assert_eq!(row.len(), self.width);
        (self.constraints_hold)(row)
            && (self.ledger)(row).iter().all(|(channel, mult, message)| {
                channel != "SP1Byte" || *mult == 0 || byte_membership().contains(message)
            })
    }
    fn build(&self, input: &[F]) -> Vec<F> {
        assert_eq!(input.len(), self.input_width);
        let row = (self.row)(input);
        assert_eq!(&row[..input.len()], input);
        row
    }
}

fn fields(values: &[u64]) -> Vec<F> {
    values.iter().map(|x| F::from_u64(*x)).collect()
}
fn values(fields: &[F]) -> Vec<u64> {
    fields.iter().map(PrimeField64::as_canonical_u64).collect()
}
fn word(value: u64) -> Vec<F> {
    fields(
        &(0..4)
            .map(|i| (value >> (16 * i)) & 65535)
            .collect::<Vec<_>>(),
    )
}
fn clock(value: u64) -> Vec<F> {
    fields(&[value >> 24, value & 0xff_ffff])
}
fn call(code: u64, arg1: u64, arg2: u64, result: u64, clk: u64) -> Vec<F> {
    let mut out = clock(clk);
    for value in [code, arg1, arg2, result] {
        out.extend(word(value));
    }
    out
}
fn state(clk: u64, bank: &[u64; 8]) -> Vec<F> {
    let mut out = clock(clk);
    for value in bank {
        out.extend(word(*value));
    }
    out
}
fn comparison(value: u64, bound: u64) -> Vec<F> {
    let mut operation = LtOperationUnsigned::<S>::default();
    operation.populate_unsigned(&mut vec![], u64::from(value < bound), value, bound);
    let mut out = vec![operation.u16_compare_operation.bit];
    out.extend(operation.u16_flags);
    out.push(operation.not_eq_inv);
    out.extend(operation.comparison_limbs);
    out.iter()
        .map(|x| F::from_u64(x.as_canonical_u64()))
        .collect()
}
fn commit_input(deferred: bool, message: &[F], previous: &[F]) -> Vec<F> {
    let value = message[10..14].iter().enumerate().fold(0, |value, (i, x)| {
        value | (x.as_canonical_u64() << (16 * i))
    });
    let mut input = message.to_vec();
    input.extend(previous);
    input.extend(comparison(
        value,
        if deferred { F::ORDER_U64 } else { 1 << 32 },
    ));
    input.extend(
        message[10..14]
            .iter()
            .map(|x| F::from_u64(x.as_canonical_u64() % 256)),
    );
    input.push(F::ONE);
    input
}
fn nonbyte(ledger: Ledger) -> Ledger {
    ledger
        .into_iter()
        .filter(|entry| entry.0 != "SP1Byte")
        .collect()
}
fn entry(channel: &str, mult: F, payload: &[F]) -> (String, u64, Vec<u64>) {
    (channel.to_owned(), mult.as_canonical_u64(), values(payload))
}
fn same_ledger(mut actual: Ledger, mut expected: Ledger) {
    actual.sort();
    expected.sort();
    assert_eq!(actual, expected);
}

#[derive(Deserialize)]
struct Reference {
    name: String,
    input: Vec<u64>,
    row: Vec<u64>,
    ledger: Ledger,
}
#[derive(Deserialize)]
struct ExitPolicyCase {
    code: u32,
    accepted: bool,
}
#[derive(Deserialize)]
struct ControlReferences {
    rows: Vec<Reference>,
    verify: Reference,
    #[serde(rename = "releaseExitPolicy")]
    release_exit_policy: Vec<ExitPolicyCase>,
}
fn references() -> ControlReferences {
    serde_json::from_str(include_str!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/host_control.reference.json"
    )))
    .unwrap()
}

#[test]
fn twenty_installed_components_match_lean_rows_and_complete_ledgers() {
    let references = references().rows;
    assert_eq!(references.len(), 20);
    for (index, (handler, reference)) in handlers().iter().zip(references).enumerate() {
        let input = fields(&reference.input);
        let row = handler.build(&input);
        assert_eq!(values(&row), reference.row, "{}", reference.name);
        assert!(handler.valid(&row), "{}", reference.name);
        same_ledger((handler.ledger)(&row), reference.ledger);
        let expected = match index {
            0 => {
                let mut input = call(0, F::ORDER_U64 - 1, u64::MAX, 0, 265);
                input.extend(comparison(F::ORDER_U64 - 1, F::ORDER_U64));
                input
            }
            1 => call(3, u64::MAX, 0, 0, 265),
            2..=17 => {
                let deferred = index >= 10;
                let slot = (index - 2) % 8;
                let code = if deferred { 26 } else { 16 };
                commit_input(
                    deferred,
                    &call(code, slot as u64, 131075, code, 265),
                    &state(1, &core::array::from_fn(|i| 100 + i as u64)),
                )
            }
            _ => state(1, &core::array::from_fn(|i| 100 + i as u64)),
        };
        assert_eq!(
            input, expected,
            "released comparison columns and native field adapter"
        );
        assert!(
            (handler.has_open_bus)(&input),
            "a row cannot close its own external buses"
        );
        let zero = handler.build(&vec![F::ZERO; handler.input_width]);
        assert_eq!(
            handler.valid(&zero),
            index >= 2,
            "commitment activity disables padding; zero terminal states remain real"
        );
        assert_eq!(
            (handler.ledger)(&zero).iter().any(|entry| entry.1 != 0),
            index < 2 || index >= 18
        );
    }
}

#[test]
fn all_commit_slots_preserve_released_executor_effects_and_literal_receipts() {
    let handlers = handlers();
    for deferred in [false, true] {
        let code = if deferred {
            SyscallCode::COMMIT_DEFERRED_PROOFS
        } else {
            SyscallCode::COMMIT
        };
        let channel = if deferred {
            "sp1.native.deferred_state"
        } else {
            "sp1.native.commit_state"
        };
        let bound = if deferred { F::ORDER_U64 } else { 1 << 32 };
        for slot in 0..8 {
            let handler = &handlers[2 + 8 * usize::from(deferred) + slot];
            for final_value in [0, 65537, bound - 1] {
                let mut instructions = vec![];
                execution::syscall(&mut instructions, code, slot as u64, 131075);
                execution::syscall(&mut instructions, code, slot as u64, final_value);
                execution::syscall(&mut instructions, SyscallCode::HALT, 0, 0);
                let (_, records) = execution::run(Sp1Program::new(instructions, 65536, 65536), &[]);
                assert_eq!(records.len(), 1);
                let record = &records[0];
                assert_eq!(record.syscall_events.len(), 3);
                let mut bank = [0u64; 8];
                let mut previous = state(0, &bank);
                for (event, access) in &record.syscall_events[..2] {
                    let result = match access.a {
                        MemoryRecordEnum::Write(write) => write.value,
                        _ => panic!("missing syscall result"),
                    };
                    let message = call(code as u64, event.arg1, event.arg2, result, event.clk);
                    let input = commit_input(deferred, &message, &previous);
                    let row = handler.build(&input);
                    assert!(handler.valid(&row));
                    bank[slot] = event.arg2;
                    let next = state(event.clk, &bank);
                    let mut declaration =
                        vec![F::from_u64(u64::from(deferred)), F::from_u64(slot as u64)];
                    declaration.extend(word(event.arg2));
                    declaration.push(F::ONE);
                    let mut expected = vec![
                        entry("sp1.native.commitment_declaration", -F::ONE, &declaration),
                        entry("sp1.native.host_call", -F::ONE, &message),
                        entry(channel, -F::ONE, &previous),
                        entry(channel, F::ONE, &next),
                    ];
                    expected.push(entry(
                        "SP1PublicValues",
                        F::ONE,
                        &public_query(if deferred { 147 } else { 145 }, 0, 0, 1),
                    ));
                    if deferred {
                        expected.push(entry(
                            "SP1PublicValues",
                            F::ONE,
                            &public_query(72, 1, slot, event.arg2),
                        ));
                    } else {
                        for (byte, value) in (event.arg2 as u32).to_le_bytes().iter().enumerate() {
                            expected.push(entry(
                                "SP1PublicValues",
                                F::ONE,
                                &public_query(32 + byte as u64, 4, slot, u64::from(*value)),
                            ));
                        }
                    }
                    same_ledger(nonbyte((handler.ledger)(&row)), expected);
                    let mut equal_clock = input.clone();
                    equal_clock[18..20].copy_from_slice(&message[..2]);
                    assert!(!handler.valid(&handler.build(&equal_clock)));
                    previous = next;
                }
                let public = if deferred {
                    record.public_values.deferred_proofs_digest
                } else {
                    record.public_values.committed_value_digest
                };
                assert_eq!(bank, public.map(u64::from));
                let terminal = &handlers[18 + usize::from(deferred)];
                let row = terminal.build(&previous);
                assert!(terminal.valid(&row));
                let mut final_state = fields(&[1 << 24, 0]);
                final_state.extend(bank.into_iter().flat_map(word));
                same_ledger(
                    nonbyte((terminal.ledger)(&row)),
                    vec![
                        entry(channel, -F::ONE, &previous),
                        entry(channel, F::ONE, &final_state),
                    ],
                );
            }
        }
    }
}

fn constrained_enter(instructions: &mut Vec<Instruction>) {
    execution::syscall(instructions, SyscallCode::ENTER_UNCONSTRAINED, u64::MAX, 17);
    // Minimal execution enters the unconstrained region; its writes roll back at EXIT. The
    // constrained trace takes the zero return and skips those instructions.
    instructions.push(Instruction::new(Opcode::BEQ, 5, 0, 16, false, true));
    execution::load_constant(instructions, 9, 99);
    execution::load_constant(instructions, 5, SyscallCode::EXIT_UNCONSTRAINED as u64);
    instructions.push(Instruction::new(Opcode::ECALL, 5, 10, 11, false, false));
}

#[test]
fn halt_and_constrained_enter_match_released_execution() {
    let handlers = handlers();
    for exit in [0, 65535, 65536, F::ORDER_U64 - 1] {
        let mut instructions = vec![];
        execution::syscall(&mut instructions, SyscallCode::HALT, exit, u64::MAX);
        let (executor, records) = execution::run(Sp1Program::new(instructions, 65536, 65536), &[]);
        assert_eq!(u64::from(executor.exit_code()), exit);
        assert_eq!(records.len(), 1);
        let event = &records[0].syscall_events[0].0;
        let message = call(0, event.arg1, event.arg2, 0, event.clk);
        let mut input = message.clone();
        input.extend(comparison(exit, F::ORDER_U64));
        let row = handlers[0].build(&input);
        assert!(handlers[0].valid(&row));
        same_ledger(
            nonbyte((handlers[0].ledger)(&row)),
            vec![
                entry("sp1.native.host_call", -F::ONE, &message),
                entry("SP1HostExit", F::ONE, &word(exit)),
            ],
        );
    }
    let mut instructions = vec![];
    constrained_enter(&mut instructions);
    execution::syscall(&mut instructions, SyscallCode::HALT, 0, 0);
    let (executor, records) = execution::run(Sp1Program::new(instructions, 65536, 65536), &[]);
    assert_eq!(executor.registers()[9], 0);
    assert_eq!(records.len(), 1);
    assert_eq!(records[0].syscall_events.len(), 2);
    let (event, access) = records[0].syscall_events[0];
    let result = match access.a {
        MemoryRecordEnum::Write(write) => write.value,
        _ => panic!("missing ENTER result"),
    };
    assert_eq!(result, 0);
    let input = call(3, event.arg1, event.arg2, result, event.clk);
    let row = handlers[1].build(&input);
    assert!(handlers[1].valid(&row));
    same_ledger(
        (handlers[1].ledger)(&row),
        vec![entry("sp1.native.host_call", -F::ONE, &input)],
    );
}

#[test]
fn verify_matches_released_x5_write_and_full_handoff() {
    let verify = handler::<verify::Ensemble>();
    let code = SyscallCode::VERIFY_SP1_PROOF as u64;
    let reference = references().verify;
    let input = call(code, u64::MAX, 1, code, 265);
    let row = verify.build(&input);
    assert_eq!(values(&input), reference.input);
    assert_eq!(values(&row), reference.row);
    same_ledger((verify.ledger)(&row), reference.ledger);
    assert!(verify.valid(&row));
    for col in [2, 5, 14, 17] {
        let mut wrong = input.clone();
        wrong[col] += F::ONE;
        assert!(!verify.valid(&verify.build(&wrong)));
    }

    for (key, digest) in [(0, 0), (u64::MAX, u64::MAX), (65537, 65539)] {
        let mut instructions = vec![];
        execution::syscall(
            &mut instructions,
            SyscallCode::VERIFY_SP1_PROOF,
            key,
            digest,
        );
        instructions.push(Instruction::new(Opcode::ADDI, 6, 5, 0, false, true));
        execution::syscall(&mut instructions, SyscallCode::HALT, 0, 0);
        let (executor, records) = execution::run(Sp1Program::new(instructions, 65536, 65536), &[]);
        assert_eq!(executor.registers()[6], code);
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].syscall_events.len(), 2);
        let (event, access) = records[0].syscall_events[0];
        assert_eq!(event.syscall_code, SyscallCode::VERIFY_SP1_PROOF);
        assert_eq!((event.arg1, event.arg2), (key, digest));
        let MemoryRecordEnum::Write(write) = access.a else {
            panic!("missing VERIFY result");
        };
        assert_eq!(write.value, code);
        let message = call(code, event.arg1, event.arg2, write.value, event.clk);
        let row = verify.build(&message);
        assert!(verify.valid(&row));
        same_ledger(
            (verify.ledger)(&row),
            vec![entry("sp1.native.host_call", -F::ONE, &message)],
        );
    }
}

#[test]
fn shared_receipt_consumes_both_released_no_effect_calls_once() {
    let shared = handler::<enter_or_verify::Ensemble>();
    assert_eq!((shared.input_width, shared.width), (18, 18));
    assert!(!shared.valid(&shared.build(&vec![F::ZERO; shared.input_width])));
    let mut instructions = vec![];
    constrained_enter(&mut instructions);
    execution::syscall(
        &mut instructions,
        SyscallCode::VERIFY_SP1_PROOF,
        u64::MAX,
        1,
    );
    execution::syscall(&mut instructions, SyscallCode::HALT, 0, 0);
    let (executor, records) = execution::run(Sp1Program::new(instructions, 65536, 65536), &[]);
    assert_eq!(executor.exit_code(), 0);
    assert_eq!(records.len(), 1);
    let events = &records[0].syscall_events;
    assert_eq!(events.len(), 3);
    assert_eq!(events[2].0.syscall_code, SyscallCode::HALT);
    let expected = [
        (SyscallCode::ENTER_UNCONSTRAINED, 0),
        (SyscallCode::VERIFY_SP1_PROOF, 27),
    ];
    for ((event, access), (code, result)) in events[..2].iter().zip(expected) {
        assert_eq!(event.syscall_code, code);
        let MemoryRecordEnum::Write(write) = &access.a else {
            panic!("missing no-effect result")
        };
        assert_eq!(write.value, result);
        let input = call(code as u64, event.arg1, event.arg2, write.value, event.clk);
        let row = shared.build(&input);
        assert!(shared.valid(&row));
        same_ledger(
            (shared.ledger)(&row),
            vec![entry("sp1.native.host_call", -F::ONE, &input)],
        );
        for col in [2, 5, 14, 17] {
            let mut wrong = input.clone();
            wrong[col] += F::ONE;
            assert!(!shared.valid(&shared.build(&wrong)));
        }
        let wrong_return = if result == 0 { 27 } else { 0 };
        let crossed = call(code as u64, event.arg1, event.arg2, wrong_return, event.clk);
        assert!(!shared.valid(&shared.build(&crossed)));
    }
}

#[test]
fn malformed_calls_bounds_and_terminal_clocks_are_rejected() {
    for (index, (handler, reference)) in handlers().iter().zip(references().rows).enumerate() {
        let input = fields(&reference.input);
        if index < 18 {
            for column in [2, 4, 14, 17] {
                let mut changed = input.clone();
                changed[column] += F::ONE;
                assert!(
                    !handler.valid(&handler.build(&changed)),
                    "handler {}, column {column}",
                    reference.name
                );
            }
        } else {
            for column in [0, 1] {
                let mut changed = input.clone();
                changed[column] = F::from_u64(1 << 24);
                assert!(!handler.valid(&handler.build(&changed)));
            }
        }
        if (2..18).contains(&index) {
            let deferred = index >= 10;
            let code = if deferred { 26 } else { 16 };
            let slot = (index - 2) % 8;
            for value in [if deferred { F::ORDER_U64 } else { 1 << 32 }, u64::MAX] {
                let input = commit_input(
                    deferred,
                    &call(code, slot as u64, value, code, 265),
                    &state(1, &[0; 8]),
                );
                assert!(!handler.valid(&handler.build(&input)));
            }
            let mut wrong_slot = input.clone();
            wrong_slot[6] += F::ONE;
            assert!(!handler.valid(&handler.build(&wrong_slot)));
        }
    }
}

const HINT_LENGTHS: [usize; 9] = [0, 1, 7, 8, 9, 16, 17, 65535, 65536];

fn hint_handlers() -> [Handler; 3] {
    [
        handler::<hint_length_empty::Ensemble>(),
        handler::<hint_length::Ensemble>(),
        handler::<hint_read::Ensemble>(),
    ]
}

fn address(value: u64) -> Vec<F> {
    word(value)[..3].to_vec()
}

fn hint_address(length: usize) -> u64 {
    if length % 2 == 0 {
        131072
    } else {
        131064
    }
}

fn hint_bytes(length: usize) -> Vec<u8> {
    (0..length).map(|index| (19 * index + 3) as u8).collect()
}

fn padded_words(bytes: &[u8]) -> Vec<u64> {
    let mut padded = bytes.to_vec();
    padded.resize(8 * (bytes.len() / 8 + 1), 0);
    padded
        .chunks_exact(8)
        .map(|chunk| u64::from_le_bytes(chunk.try_into().unwrap()))
        .collect()
}

fn queue_state(clk: u64, head: u64, allocated: u64) -> Vec<F> {
    [clock(clk), address(head), address(allocated)].concat()
}

fn node(pointer: u64, tail: u64, length: u64) -> Vec<F> {
    [address(pointer), address(tail), word(length)].concat()
}

fn length_input(message: &[F], previous: &[F], record: &[F]) -> Vec<F> {
    [message, previous, record, &[F::ONE]].concat()
}

fn read_input(
    message: &[F],
    previous: &[F],
    record: &[F],
    start: u64,
    length: u64,
    last: u64,
) -> Vec<F> {
    let mut input = [message, previous, record].concat();
    input.extend(address(start));
    input.extend(
        word(start)[..3]
            .iter()
            .map(|x| F::from_u64(x.as_canonical_u64() / 8)),
    );
    input.extend(word(length));
    input.extend(
        word(length)[..3]
            .iter()
            .map(|x| F::from_u64(x.as_canonical_u64() / 8)),
    );
    input.extend(address(start + 8 * (length / 8)));
    input.extend(address(length / 8 + 1));
    input.extend(address(length / 8));
    input.extend(word(last));
    input.push(F::ONE);
    input
}

#[test]
fn hint_handlers_match_lean_constructor_rows_and_complete_ledgers() {
    let references: Vec<Reference> = serde_json::from_str(include_str!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/host_hints.reference.json"
    )))
    .unwrap();
    assert_eq!(references.len(), 1 + 2 * HINT_LENGTHS.len());
    let handlers = hint_handlers();
    for (index, reference) in references.into_iter().enumerate() {
        let (handler_index, input) = if index == 0 {
            (
                0,
                length_input(
                    &call(SyscallCode::HINT_LEN as u64, u64::MAX, 17, u64::MAX, 265),
                    &queue_state(1, 0, 0),
                    &vec![F::ZERO; 10],
                ),
            )
        } else {
            let length = HINT_LENGTHS[(index - 1) / 2];
            let previous = queue_state(1, 2, 2);
            let record = node(2, 1, length as u64);
            if index % 2 == 1 {
                (
                    1,
                    length_input(
                        &call(
                            SyscallCode::HINT_LEN as u64,
                            u64::MAX,
                            17,
                            length as u64,
                            265,
                        ),
                        &previous,
                        &record,
                    ),
                )
            } else {
                let start = hint_address(length);
                let words = padded_words(&hint_bytes(length));
                (
                    2,
                    read_input(
                        &call(
                            SyscallCode::HINT_READ as u64,
                            start,
                            length as u64,
                            SyscallCode::HINT_READ as u64,
                            265,
                        ),
                        &previous,
                        &record,
                        start,
                        length as u64,
                        *words.last().unwrap(),
                    ),
                )
            }
        };
        let handler = &handlers[handler_index];
        assert_eq!(values(&input), reference.input, "{}", reference.name);
        let row = handler.build(&input);
        assert!(handler.valid(&row));
        assert_eq!(values(&row), reference.row);
        same_ledger((handler.ledger)(&row), reference.ledger);
        assert!((handler.has_open_bus)(&input));
        assert!(handler.valid(&handler.build(&vec![F::ZERO; handler.input_width])));
    }
}

#[test]
fn hint_queue_effects_match_released_execution_and_final_padded_words() {
    let handlers = hint_handlers();
    for length in std::iter::once(None).chain(HINT_LENGTHS.map(Some)) {
        let hints = length
            .map(|length| vec![hint_bytes(length), vec![99]])
            .unwrap_or_default();
        let mut instructions = vec![];
        for _ in 0..2 {
            execution::syscall(&mut instructions, SyscallCode::HINT_LEN, u64::MAX, 17);
        }
        if let Some(length) = length {
            execution::syscall(
                &mut instructions,
                SyscallCode::HINT_READ,
                hint_address(length),
                length as u64,
            );
            execution::syscall(&mut instructions, SyscallCode::HINT_LEN, u64::MAX, 17);
            execution::syscall(&mut instructions, SyscallCode::HINT_READ, 262144, 1);
            execution::syscall(&mut instructions, SyscallCode::HINT_LEN, u64::MAX, 17);
        }
        execution::syscall(&mut instructions, SyscallCode::HALT, 0, 0);
        let mut program = Sp1Program::new(instructions, 65536, 65536);
        let starts = length
            .map(|length| vec![hint_address(length), 262144])
            .unwrap_or_default();
        for (bytes, start) in hints.iter().zip(&starts) {
            for index in 0..=padded_words(bytes).len() {
                std::sync::Arc::make_mut(&mut program.memory_image)
                    .insert(start + 8 * index as u64, u64::MAX);
            }
        }
        let (executor, records) = execution::run(program, &hints);
        assert_eq!(records.len(), 1);
        assert_eq!(
            records[0].syscall_events.len(),
            if length.is_some() { 7 } else { 3 }
        );
        let allocated = hints.len() as u64;
        let mut head = allocated;
        let mut previous = queue_state(0, head, allocated);
        let mut remaining = std::collections::VecDeque::from(hints.clone());
        for (event, access) in &records[0].syscall_events[..records[0].syscall_events.len() - 1] {
            let result = match access.a {
                MemoryRecordEnum::Write(write) => write.value,
                _ => panic!("missing hint syscall result"),
            };
            let message = call(
                event.syscall_code as u64,
                event.arg1,
                event.arg2,
                result,
                event.clk,
            );
            let record = remaining
                .front()
                .map(|bytes| node(head, head - 1, bytes.len() as u64))
                .unwrap_or_else(|| vec![F::ZERO; 10]);
            let mut expected = vec![
                entry("sp1.native.host_call", -F::ONE, &message),
                entry("sp1.native.hint_queue_state", -F::ONE, &previous),
            ];
            let (handler_index, input) = if event.syscall_code == SyscallCode::HINT_LEN {
                assert_eq!(
                    result,
                    remaining
                        .front()
                        .map(|bytes| bytes.len() as u64)
                        .unwrap_or(u64::MAX)
                );
                if head != 0 {
                    expected.push(entry("sp1.native.hint_node", -F::ONE, &record));
                }
                (
                    usize::from(head != 0),
                    length_input(&message, &previous, &record),
                )
            } else {
                assert_eq!(event.syscall_code, SyscallCode::HINT_READ);
                assert_eq!(result, SyscallCode::HINT_READ as u64);
                let bytes = remaining.pop_front().unwrap();
                assert_eq!(event.arg2, bytes.len() as u64);
                let words = padded_words(&bytes);
                for (index, word) in words.iter().enumerate() {
                    assert_eq!(
                        executor
                            .get_memory_value(event.arg1 + 8 * index as u64)
                            .value,
                        *word
                    );
                }
                assert_eq!(
                    executor
                        .get_memory_value(event.arg1 + 8 * words.len() as u64)
                        .value,
                    u64::MAX
                );
                let last_index = words.len() as u64 - 1;
                let last_address = event.arg1 + 8 * last_index;
                let last_value = executor.get_memory_value(last_address).value;
                let input = read_input(
                    &message, &previous, &record, event.arg1, event.arg2, last_value,
                );
                expected.push(entry("sp1.native.hint_node", -F::ONE, &record));
                expected.push(entry(
                    "sp1.native.hint_word",
                    -F::ONE,
                    &[
                        address(head),
                        address(last_index),
                        word(last_value),
                        vec![F::ONE],
                    ]
                    .concat(),
                ));
                expected.push(entry(
                    "sp1.native.hint_read_state",
                    F::ONE,
                    &[
                        clock(event.clk),
                        address(head),
                        address(0),
                        address(event.arg1),
                    ]
                    .concat(),
                ));
                expected.push(entry(
                    "sp1.native.hint_read_state",
                    -F::ONE,
                    &[
                        clock(event.clk),
                        address(head),
                        address(words.len() as u64),
                        address(last_address),
                    ]
                    .concat(),
                ));
                head -= 1;
                (2, input)
            };
            let next = queue_state(event.clk, head, allocated);
            expected.push(entry("sp1.native.hint_queue_state", F::ONE, &next));
            let handler = &handlers[handler_index];
            let row = handler.build(&input);
            assert!(handler.valid(&row));
            same_ledger(nonbyte((handler.ledger)(&row)), expected);
            previous = next;
        }
        assert!(remaining.is_empty());
        assert_eq!(head, 0);
    }
}

#[test]
fn malformed_hint_calls_clocks_and_spans_are_rejected() {
    let handlers = hint_handlers();
    let message = call(
        SyscallCode::HINT_READ as u64,
        131072,
        9,
        SyscallCode::HINT_READ as u64,
        265,
    );
    let previous = queue_state(1, 2, 2);
    let record = node(2, 1, 9);
    let input = read_input(&message, &previous, &record, 131072, 9, 155);
    let length = length_input(
        &call(SyscallCode::HINT_LEN as u64, u64::MAX, 17, 9, 265),
        &previous,
        &record,
    );
    let empty = length_input(
        &call(SyscallCode::HINT_LEN as u64, 0, 0, u64::MAX, 265),
        &queue_state(1, 0, 2),
        &vec![F::ZERO; 10],
    );
    for (handler, input) in handlers.iter().zip([empty, length, input.clone()]) {
        assert!(handler.valid(&handler.build(&input)));
        for column in [2, 4, 14, 17] {
            let mut changed = input.clone();
            changed[column] += F::ONE;
            assert!(!handler.valid(&handler.build(&changed)));
        }
        let mut equal_clock = input.clone();
        equal_clock[18..20].copy_from_slice(&input[..2]);
        assert!(!handler.valid(&handler.build(&equal_clock)));
        let mut wrong_head = input.clone();
        wrong_head[20] += F::ONE;
        assert!(!handler.valid(&handler.build(&wrong_head)));
    }
    for column in [6, 10, 36, 39, 42, 46, 49, 52, 55] {
        let mut changed = input.clone();
        changed[column] += F::ONE;
        assert!(
            !handlers[2].valid(&handlers[2].build(&changed)),
            "column {column}"
        );
    }
    for (start, length) in [
        (65528, 9),
        (131073, 9),
        ((1 << 48) - 8, 8),
        (131072, 1 << 48),
    ] {
        let message = call(
            SyscallCode::HINT_READ as u64,
            start,
            length,
            SyscallCode::HINT_READ as u64,
            265,
        );
        let changed = read_input(&message, &previous, &node(2, 1, length), start, length, 0);
        assert!(!handlers[2].valid(&handlers[2].build(&changed)));
    }
    // The handler requests an authenticated final word. Its local assertions alone do not bind
    // that word to source bytes; preserve this boundary instead of treating an open bus as proof.
    let mut changed = input.clone();
    changed[58] += F::ONE;
    assert_ne!(
        nonbyte((handlers[2].ledger)(&handlers[2].build(&changed))),
        nonbyte((handlers[2].ledger)(&handlers[2].build(&input)))
    );
    assert!((handlers[2].has_open_bus)(&changed));
}

#[test]
fn commitment_and_hint_padding_retains_occurrences_without_executing_a_call() {
    let handlers = handlers();
    let hints = hint_handlers();
    for handler in handlers[2..18].iter().chain(hints.iter()) {
        let mut input = vec![F::from_u64(42); handler.input_width];
        let activity = input.len() - 1;
        input[activity] = F::ZERO;
        let row = handler.build(&input);
        assert!(handler.valid(&row));
        let physical = (handler.ledger)(&row);
        assert!(!physical.is_empty());
        assert!(physical.iter().all(|entry| entry.1 == 0));
        for enabled in [F::ONE, F::from_u64(2), -F::ONE] {
            input[activity] = enabled;
            assert!(!handler.valid(&handler.build(&input)));
        }
    }
}

#[test]
fn native_release_exit_policy_matches_the_default_released_verifier_policy() {
    let cases = references().release_exit_policy;
    assert_eq!(
        cases.iter().map(|case| case.code).collect::<Vec<_>>(),
        vec![0, 1, 2, 3, 65536, F::ORDER_U64 as u32 - 1, u32::MAX]
    );
    for case in cases {
        assert_eq!(case.accepted, case.code == 0);
        assert_eq!(
            case.accepted,
            sp1_core_executor::StatusCode::ANY.is_accepted_code(case.code)
        );
    }
}

#[test]
fn native_write_packet_and_octets_reproduce_released_public_output() {
    let base = 262144u64;
    let memory = [
        0x0123_4567_89ab_cdefu64,
        0xfedc_ba98_7654_3210,
        0x1020_3040_5060_7080,
        0x1020_3040_5060_7080,
    ];
    let descriptor = (1u64 << 32) | 13;
    let packet = handler::<write_packet::Ensemble>();
    let route = handler::<write_route::Ensemble>();
    let octets = handler::<write_octets::Ensemble>();

    let opening = handler::<write_quiet_opening::Ensemble>();
    for (offset, length, repetitions) in [
        (0, 0, 1),
        (7, 0, 1),
        (0, 8, 1),
        (7, 10, 1),
        (5, 16, 1),
        (1, 28, 2),
    ] {
        let address = base + offset;
        let mut instructions = vec![];
        execution::load_constant(&mut instructions, 12, length);
        for _ in 0..repetitions {
            execution::syscall(&mut instructions, SyscallCode::WRITE, descriptor, address);
        }
        execution::syscall(&mut instructions, SyscallCode::HALT, 0, 0);
        let mut program = Sp1Program::new(instructions, 65536, 65536);
        for (index, value) in memory.iter().enumerate() {
            std::sync::Arc::make_mut(&mut program.memory_image)
                .insert(base + 8 * index as u64, *value);
        }
        let (executor, records) = execution::run(program, &[]);
        assert_eq!(records.len(), 1);
        let record = &records[0];
        let (halt, writes) = record.syscall_events.split_last().unwrap();
        assert_eq!(halt.0.syscall_code, SyscallCode::HALT);
        assert_eq!(writes.len(), repetitions);
        assert!(writes
            .iter()
            .all(|(event, _)| event.syscall_code == SyscallCode::WRITE
                && event.arg1 == descriptor
                && event.arg2 == address));
        let guest_words: Vec<_> = (0..memory.len())
            .map(|index| record.program.memory_image[&(base + 8 * index as u64)])
            .collect();
        let (event, accesses) = &writes[0];
        let MemoryRecordEnum::Write(writeback) = accesses.a else {
            panic!("released ECALL must write x5")
        };
        let clk = event.clk;
        let length = executor.registers()[12];
        let mut input = fields(&[clk & 65535, (clk >> 16) & 255, (clk >> 24) & 255, clk >> 32]);
        input.extend(word(event.arg1));
        input.extend(word(event.arg2));
        input.extend(word(length));
        input.push(F::ONE);
        let row = packet.build(&input);
        assert!(packet.valid(&row));
        let time = &word(clk)[..3];
        let header = [time, &word(event.arg1), &word(event.arg2), &word(length)].concat();
        let register = [&word(12)[..3], time, &word(length)].concat();
        same_ledger(
            (packet.ledger)(&row),
            vec![
                entry(
                    "sp1.native.host_call",
                    -F::ONE,
                    &call(2, event.arg1, event.arg2, writeback.value, clk),
                ),
                entry("sp1.native.write_probe", -F::ONE, &register),
                entry("sp1.native.write_packet", F::ONE, &header),
            ],
        );

        let classified = [header.as_slice(), &fields(&[13])].concat();
        let route_row = route.build(&[classified.as_slice(), &[F::ONE]].concat());
        assert!(route.valid(&route_row));
        same_ledger(
            nonbyte((route.ledger)(&route_row)),
            vec![
                entry("sp1.native.write_effect_header", -F::ONE, &header),
                entry("sp1.native.write_effect_request", F::ONE, &classified),
            ],
        );

        let mut observed = Vec::new();
        for (index, value) in guest_words
            .iter()
            .take((offset + length).div_ceil(8) as usize)
            .enumerate()
        {
            let key = &word(base + 8 * index as u64)[..3];
            let read = [key, time, &word(*value)].concat();
            let row = octets.build(&[read.as_slice(), &[F::ONE]].concat());
            assert!(octets.valid(&row));
            let bytes = value.to_le_bytes().map(F::from_u8);
            same_ledger(
                (octets.ledger)(&row),
                vec![
                    entry("sp1.native.write_buffer_value", -F::ONE, &read),
                    entry(
                        "sp1.native.write_effect_octets",
                        F::ONE,
                        &[key, time, &bytes].concat(),
                    ),
                ],
            );
            observed.extend(bytes.iter().map(|b| b.as_canonical_u64() as u8));
        }
        let selected: Vec<_> = observed
            .into_iter()
            .skip(offset as usize)
            .take(length as usize)
            .collect();
        assert_eq!(
            executor.public_values_stream(),
            &selected.repeat(writes.len())
        );

        // The native opening supplies the aligned reads omitted from the stock WRITE trace.
        // Its ordered keys are the released local-memory addresses and the observed x12.
        let mut keys: Vec<_> = record
            .cpu_local_memory_access
            .iter()
            .map(|event| event.addr)
            .collect();
        keys.push(12);
        keys.sort_unstable();
        keys.dedup();
        let first_requested = address & !7;
        let past_requested = first_requested + 8 * (offset + length).div_ceil(8);
        let mut source_lo = base;
        for run in guest_words.chunk_by(|a, b| a == b) {
            let source_hi = source_lo + 8 * run.len() as u64;
            let first = first_requested.max(source_lo);
            let past = past_requested.min(source_hi);
            if first < past {
                let last = past - 8;
                let pos = keys.partition_point(|&key| key < first);
                let previous = keys[..pos].last().map_or(0, |key| key + 1);
                let next = keys.get(pos).copied().unwrap_or(1u64 << 48);
                assert!(last < next);
                let current = next + 1;

                let value = word(run[0]);
                let first_key = &word(first)[..3];
                let last_key = &word(last)[..3];
                let gap = [word(previous), word(current)].concat();
                let source = [word(source_lo), word(source_hi), value.clone()].concat();
                let count = (past - first) / 8 * writes.len() as u64;
                let input = [
                    gap.as_slice(),
                    &source,
                    first_key,
                    last_key,
                    &[F::from_u64(count), F::ONE],
                ]
                .concat();
                let row = opening.build(&input);
                assert!(opening.valid(&row));
                let version = [
                    first_key,
                    last_key,
                    &word(0)[..3],
                    &word((1u64 << 48) - 1)[..3],
                    &value,
                ]
                .concat();
                same_ledger(
                    (opening.ledger)(&row),
                    vec![
                        entry(
                            "sp1.native.write_source_words",
                            -F::ONE,
                            &[source.as_slice(), &[F::ONE]].concat(),
                        ),
                        entry("sp1.native.memory_gap", -F::ONE, &gap),
                        entry("sp1.native.write_version", F::from_u64(count), &version),
                    ],
                );
            }
            source_lo = source_hi;
        }
    }
}
