extern crate alloc;

#[allow(dead_code)]
#[path = "support/assembly.rs"]
mod assembly;
#[allow(dead_code)]
#[path = "support/backend.rs"]
mod backend;
#[allow(dead_code)]
#[path = "support/execution.rs"]
mod execution;
#[allow(dead_code)]
#[path = "support/export.rs"]
mod export_support;
#[path = "support/fixture.rs"]
mod fixture;
#[path = "support/host.rs"]
mod host;

use assembly::{fields, physical_balance};
use clean_backend::{
    witness_generation::{Direction, Program, WitnessData},
    GeneratedAirSpec,
};
use fixture::fixture;
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear as F;
use p3_matrix::dense::RowMajorMatrix;
use sp1_core_executor::{ExecutionRecord, Instruction, Opcode, Program as Sp1Program, SyscallCode};
use sp1_primitives::consts::fd::FD_PUBLIC_VALUES;

fixture!(mixed, installed_complete_payload);
fixture!(empty, installed_complete_payload_empty);
fixture!(handlers, installed_complete_handlers);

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

fn checked<P: Program<F> + GeneratedAirSpec>(
    reference: &serde_json::Value,
    suffix: &[usize],
) -> (Vec<F>, Vec<Vec<Vec<F>>>) {
    let public = fields(&reference["publicInput"]);
    let expected = &reference["witness"];
    let tables: Vec<Vec<Vec<F>>> = expected["tables"]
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

    (public, tables)
}

fn check_changed_rank<P: Program<F> + GeneratedAirSpec>(
    reference: &serde_json::Value,
    suffix: &[usize],
) {
    let (public, mut tables) = checked::<P>(reference, suffix);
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
    check_changed_rank::<mixed::Ensemble>(&mixed::reference(), &[1, 4, 8, 4, 1]);
}

#[test]
fn empty_native_compiler_rows_close_only_the_zero_rank_payload_endpoint() {
    check_changed_rank::<empty::Ensemble>(&empty::reference(), &[0, 0, 0, 0, 1]);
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
// This code is decoded independently of the raw RV64 words supplied to Lean. Only
// the unconstrained path reaches EXIT. The recorded path reads its own hint length
// into a1, then passes the same byte count and buffer to WRITE.
fn released_guest() -> Sp1Program {
    let addi = |rd, rs, imm| Instruction::new(Opcode::ADDI, rd, rs, imm, false, true);
    let set = |code: SyscallCode| addi(5, 0, code as u64);
    let ecall = || Instruction::new(Opcode::ECALL, 5, 10, 11, false, false);
    let code = vec![
        set(SyscallCode::ENTER_UNCONSTRAINED),
        ecall(),
        Instruction::new(Opcode::BEQ, 5, 0, 12, false, true),
        set(SyscallCode::EXIT_UNCONSTRAINED),
        ecall(),
        set(SyscallCode::VERIFY_SP1_PROOF),
        ecall(),
        set(SyscallCode::HINT_LEN),
        ecall(),
        addi(11, 5, 0),
        Instruction::new(Opcode::LUI, 10, 131072, 0, true, true),
        set(SyscallCode::HINT_READ),
        ecall(),
        addi(12, 11, 0),
        addi(11, 10, 0),
        addi(10, 0, u64::from(FD_PUBLIC_VALUES)),
        set(SyscallCode::WRITE),
        ecall(),
        addi(10, 0, 0),
        addi(11, 0, 42),
        set(SyscallCode::COMMIT),
        ecall(),
        addi(10, 0, 1),
        addi(11, 0, 7),
        set(SyscallCode::COMMIT_DEFERRED_PROOFS),
        ecall(),
        addi(10, 0, 0),
        set(SyscallCode::HALT),
        ecall(),
    ];
    Sp1Program::new(code, 65536, 65536)
}

fn limbs(value: u64) -> [F; 4] {
    core::array::from_fn(|i| F::from_u64((value >> (16 * i)) & 65535))
}

fn check_receipts(record: &ExecutionRecord, public: &[F], tables: &mut [Vec<Vec<F>>]) {
    // Slot 65 receives two different calls. The declaration slots are selected by a0.
    let receivers = [
        (SyscallCode::ENTER_UNCONSTRAINED, 65, 0),
        (SyscallCode::VERIFY_SP1_PROOF, 65, 1),
        (SyscallCode::HINT_LEN, 82, 0),
        (SyscallCode::HINT_READ, 63, 0),
        (SyscallCode::WRITE, 100, 0),
        (SyscallCode::COMMIT, 66, 0),
        (SyscallCode::COMMIT_DEFERRED_PROOFS, 75, 0),
        (SyscallCode::HALT, 64, 0),
    ];
    assert_eq!(record.syscall_events.len(), receivers.len());
    assert_eq!(tables[58].len(), receivers.len());
    for (i, (code, slot, position)) in receivers.into_iter().enumerate() {
        let (event, access) = &record.syscall_events[i];
        assert_eq!(event.syscall_code, code);
        let mut message = vec![
            F::from_u64(event.clk >> 24),
            F::from_u64(event.clk & 0xffffff),
        ];
        for word in [
            code as u64,
            event.arg1,
            event.arg2,
            access.a.current_record().value,
        ] {
            message.extend(limbs(word));
        }
        for (table, row, direction) in [(58, i, Direction::Push), (slot, position, Direction::Pull)]
        {
            let active: Vec<_> =
                <handlers::Ensemble as Program<F>>::interactions(table, &tables[table][row])
                    .into_iter()
                    .filter(|entry| {
                        entry.channel == "sp1.native.host_call" && entry.multiplicity != F::ZERO
                    })
                    .collect();
            assert_eq!(active.len(), 1, "{code:?} at table {table}");
            assert_eq!(active[0].direction, direction);
            assert_eq!(active[0].multiplicity, F::ONE);
            assert_eq!(active[0].message, message, "{code:?} at table {table}");
        }
        let omitted = tables[slot].remove(position);
        assert!(
            !physical_balance::<handlers::Ensemble>(public, tables),
            "omitted {code:?}"
        );
        tables[slot].insert(position, omitted);
    }
}

#[test]
fn released_guest_matches_all_eight_handlers_in_the_complete_assembly() {
    let (executor, records) = execution::run(released_guest(), &[vec![42, 7]]);
    assert_eq!(records.len(), 1);
    let record = &records[0];
    assert_eq!(record.cpu_event_count, 27);
    assert_eq!(record.branch_events.len(), 1);
    assert_eq!(record.branch_events[0].0.next_pc, 65556);
    let pv = &record.public_values;
    let (public, mut tables) =
        checked::<handlers::Ensemble>(&handlers::reference(), &[1, 2, 4, 2, 1]);
    assert_eq!(tables[120].len(), 1);
    assert_eq!(tables[120][0][0], F::from_u32(record.cpu_event_count));
    assembly::check_endpoints(
        &public,
        (pv.initial_timestamp, pv.pc_start),
        (pv.last_timestamp, pv.next_pc),
    );
    host::check_host_instructions(record, (pv.initial_timestamp, 1), 8, &tables[58]);
    check_receipts(record, &public, &mut tables);

    // Check both declarations, including every unused slot, against the released shard.
    assert_eq!(public[14], F::from_u64(u64::from(pv.exit_code)));
    assert_eq!(
        public[15],
        F::from_bool(pv.initial_timestamp != pv.last_timestamp)
    );
    for slot in 0..8 {
        let bytes = pv.committed_value_digest[slot]
            .to_le_bytes()
            .map(F::from_u8);
        assert_eq!(&public[16 + 4 * slot..20 + 4 * slot], &bytes);
        assert_eq!(
            public[48 + slot],
            F::from_u32(pv.deferred_proofs_digest[slot])
        );
    }
    assert_eq!(public[56], F::from_u32(pv.commit_syscall));
    assert_eq!(public[57], F::from_u32(pv.commit_deferred_syscall));

    // A two-byte read changes one RAM word. The public stream consumes exactly that prefix.
    let value = executor.get_memory_value(131072).value;
    assert_eq!(value, 0x072a);
    assert_eq!(tables[95].len(), 1);
    assert_eq!(&tables[95][0][2..5], &limbs(131072)[..3]);
    assert_eq!(&tables[95][0][5..9], &limbs(value));
    assert_eq!(tables[96].len(), 32);
    for (register, row) in tables[96].iter().enumerate() {
        assert_eq!(row[0], F::from_usize(register));
        assert_eq!(&row[1..5], &limbs(executor.registers()[register]));
    }
    let bytes = executor.public_values_stream();
    assert_eq!(bytes, &[42, 7]);
    assert_eq!(tables[110].len(), 1);
    let block = &tables[110][0];
    assert_eq!(block[0], F::from_u32(FD_PUBLIC_VALUES));
    assert_eq!(block[10], F::from_usize(bytes.len()));
    assert_eq!(
        &block[11..11 + bytes.len()],
        bytes.iter().copied().map(F::from_u8).collect::<Vec<_>>()
    );
}
