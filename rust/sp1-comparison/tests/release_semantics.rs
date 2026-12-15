//! Source-side regression cases for behavior reviewed during the release migration.
//! These call the released executor; they are not a proof of Lean/executor equivalence.

#[allow(dead_code)]
#[path = "support/execution.rs"]
mod execution;

use sp1_core_executor::{
    chunked_memory_init_events, Instruction, MinimalExecutor, Opcode, Program, SupervisorMode,
    SyscallCode,
};
use sp1_primitives::consts::STACK_TOP;
use std::sync::Arc;

/// An ELF64 with executable instructions and a separate partially initialized data segment.
fn elf_with_zero_fill(code: &[u32], bytes: &[u8], memory_size: usize) -> Vec<u8> {
    let code_size = code.len() * 4;
    let data_offset = 176 + code_size;
    let mut elf = vec![0u8; data_offset + bytes.len()];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&243u16.to_le_bytes()); // EM_RISCV
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&STACK_TOP.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // program headers
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());
    for (offset, flags, file_offset, address, file_size, mem_size) in [
        (
            64,
            5u32,
            176u64,
            STACK_TOP,
            code_size as u64,
            code_size as u64,
        ),
        (
            120,
            6,
            data_offset as u64,
            STACK_TOP + 4096,
            bytes.len() as u64,
            memory_size as u64,
        ),
    ] {
        elf[offset..offset + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        elf[offset + 4..offset + 8].copy_from_slice(&flags.to_le_bytes());
        for (field, value) in [
            (8, file_offset),
            (16, address),
            (24, address),
            (32, file_size),
            (40, mem_size),
            (48, 4),
        ] {
            elf[offset + field..offset + field + 8].copy_from_slice(&value.to_le_bytes());
        }
    }
    for (dest, word) in elf[176..data_offset].chunks_exact_mut(4).zip(code) {
        dest.copy_from_slice(&word.to_le_bytes());
    }
    elf[data_offset..].copy_from_slice(bytes);
    elf
}

#[test]
fn loader_preserves_file_bytes_when_zero_fill_shares_a_word() {
    for length in 1..=16 {
        let bytes: Vec<u8> = (1..=length as u8).collect();
        let program = Program::from(&elf_with_zero_fill(&[0x13], &bytes, 24)).unwrap();
        let mut expected = [0u8; 24];
        expected[..length].copy_from_slice(&bytes);
        for (index, word) in expected.chunks_exact(8).enumerate() {
            assert_eq!(
                program.memory_image[&(STACK_TOP + 4096 + 8 * index as u64)],
                u64::from_le_bytes(word.try_into().unwrap()),
                "file length {length}, word {index}"
            );
        }
    }
}

#[test]
fn elf_loader_matches_lean() {
    let cases: Vec<serde_json::Value> =
        serde_json::from_str(include_str!("fixtures/elf-loader.json")).unwrap();
    for c in cases {
        let file: Vec<u8> = serde_json::from_value(c["elf"].clone()).unwrap();
        let p = Program::from(&file).unwrap();
        let words: Vec<_> = p.memory_image.iter().map(|(&a, &v)| [a, v]).collect();
        let pages: Vec<_> = p
            .page_prot_image
            .iter()
            .map(|(&a, &v)| [a, u64::from(v)])
            .collect();
        for (mut rows, field) in [(words, "words"), (pages, "pages")] {
            rows.sort_unstable();
            assert_eq!(serde_json::json!(rows), c[field], "{}", c["name"]);
        }
        assert_eq!(p.pc_start_abs, c["entry"].as_u64().unwrap());
        assert_eq!(p.pc_base, c["base"].as_u64().unwrap());
        assert_eq!(serde_json::json!(p.instructions_encoded.unwrap()), c["rom"]);
        assert_eq!(serde_json::json!(p.untrusted_memory), c["heap"]);
        assert_eq!(p.enable_untrusted_programs, !c["heap"].is_null());
        let mut wrong_machine = file.clone();
        wrong_machine[18] = 3;
        assert!(Program::from(&wrong_machine).is_err());
        assert!(Program::from(&file[..40]).is_err());
    }
}

#[test]
fn initialization_events_do_not_add_an_empty_trailing_word() {
    // Unlike HINT_READ, this helper emits only occupied words. Preserve that distinction.
    for length in 0usize..=24 {
        let bytes: Vec<u8> = (1..=length as u8).collect();
        let events = chunked_memory_init_events(STACK_TOP, &bytes);
        assert_eq!(events.len(), length.div_ceil(8));
        for (index, event) in events.iter().enumerate() {
            let expected = bytes[index * 8..]
                .iter()
                .take(8)
                .enumerate()
                .fold(0u64, |word, (byte, value)| {
                    word | (u64::from(*value) << (8 * byte))
                });
            assert_eq!(event.addr, STACK_TOP + 8 * index as u64);
            assert_eq!(event.value, expected);
        }
    }
}

fn run(program: Program, hint: Option<&[u8]>) -> MinimalExecutor<SupervisorMode> {
    let mut executor = MinimalExecutor::<SupervisorMode>::new(Arc::new(program), false, Some(1024));
    if let Some(bytes) = hint {
        executor.with_input(bytes);
    }
    // Bounded even if a bad control-flow change stops reaching HALT.
    for _ in 0..4 {
        if executor.execute_chunk().is_none() {
            assert!(executor.is_done());
            assert_eq!(executor.exit_code(), 0);
            return executor;
        }
    }
    panic!("short regression program failed to halt");
}

#[test]
fn executor_sign_extends_auipc_and_jumps_at_wide_pc_bases() {
    // Linux x86 CI executes the JIT fixes; macOS exercises the portable implementation.
    for base in [STACK_TOP, 0x8000_0000] {
        let negative = 0xffff_ffff_8000_0000;
        let program = Program::new(
            vec![
                Instruction::new(Opcode::AUIPC, 6, negative, 0, true, true),
                Instruction::new(Opcode::AUIPC, 7, 0, 0, true, true),
                Instruction::new(Opcode::ADDI, 7, 7, 16, false, true),
                Instruction::new(Opcode::JALR, 0, 7, 0, false, true),
                Instruction::new(Opcode::ADDI, 6, 0, 123, false, true), // must be skipped
                Instruction::new(Opcode::ECALL, 5, 10, 11, false, false), // x5 = HALT
            ],
            base,
            base,
        );
        let executor = run(program, None);
        assert_eq!(executor.registers()[6], base.wrapping_add(negative));
        assert_eq!(executor.registers()[7], base + 20);
        assert_eq!(executor.registers()[0], 0);
    }
}

#[test]
fn hint_read_always_writes_its_final_padded_word() {
    let address = STACK_TOP + 4096;
    for length in [0usize, 1, 7, 8, 9, 16] {
        let bytes: Vec<u8> = (1..=length as u8).collect();
        let mut program = Program::new(
            vec![
                Instruction::new(Opcode::LUI, 10, address, 0, true, true),
                Instruction::new(Opcode::ADDI, 11, 0, length as u64, false, true),
                Instruction::new(
                    Opcode::ADDI,
                    5,
                    0,
                    SyscallCode::HINT_READ as u64,
                    false,
                    true,
                ),
                Instruction::new(Opcode::ECALL, 5, 10, 11, false, false),
                Instruction::new(Opcode::ADDI, 5, 0, 0, false, true),
                Instruction::new(Opcode::ADDI, 10, 0, 0, false, true), // HALT success
                Instruction::new(Opcode::ECALL, 5, 10, 11, false, false),
            ],
            STACK_TOP,
            STACK_TOP,
        );
        let word_count = length / 8 + 1;
        for index in 0..=word_count {
            Arc::make_mut(&mut program.memory_image).insert(address + 8 * index as u64, u64::MAX);
        }
        let executor = run(program, Some(&bytes));
        let mut expected = bytes.clone();
        expected.resize(word_count * 8, 0);
        for (index, word) in expected.chunks_exact(8).enumerate() {
            assert_eq!(
                executor.get_memory_value(address + 8 * index as u64).value,
                u64::from_le_bytes(word.try_into().unwrap()),
                "hint length {length}, word {index}"
            );
        }
        assert_eq!(
            executor
                .get_memory_value(address + 8 * word_count as u64)
                .value,
            u64::MAX
        );
    }
}

#[test]
fn remw_overflow_clears_a_nonzero_previous_remainder() {
    // Default Linux x86 runs the JIT; mprotect and macOS use released portable execution.
    let program = Program::new(
        vec![
            Instruction::new(Opcode::ADDI, 1, 0, 100, false, true),
            Instruction::new(Opcode::ADDI, 2, 0, 7, false, true),
            Instruction::new(Opcode::LUI, 3, 0xffff_ffff_8000_0000, 0, true, true),
            Instruction::new(Opcode::ADDI, 4, 0, u64::MAX, false, true),
            Instruction::new(Opcode::REMW, 6, 1, 2, false, false),
            Instruction::new(Opcode::REMW, 7, 3, 4, false, false),
            Instruction::new(Opcode::DIVW, 8, 3, 4, false, false),
            Instruction::new(Opcode::ECALL, 5, 10, 11, false, false),
        ],
        STACK_TOP,
        STACK_TOP,
    );
    let executor = run(program, None);
    assert_eq!(executor.registers()[6], 2);
    assert_eq!(executor.registers()[7], 0);
    assert_eq!(executor.registers()[8], 0xffff_ffff_8000_0000);
}

#[test]
fn verify_ignores_invalid_pointers_and_preserves_the_hint_queue() {
    let address = STACK_TOP + 4096;
    for (key, values) in [
        (0, 0),
        (u64::MAX, u64::MAX),
        (address, address),
        (address + 1, address + 32),
    ] {
        let mut code = vec![];
        execution::syscall(&mut code, SyscallCode::VERIFY_SP1_PROOF, key, values);
        code.push(Instruction::new(Opcode::ADDI, 6, 5, 0, false, true));
        execution::syscall(&mut code, SyscallCode::HINT_READ, address, 3);
        execution::syscall(&mut code, SyscallCode::HALT, 0, 0);
        let mut program = Program::new(code, STACK_TOP, STACK_TOP);
        Arc::make_mut(&mut program.memory_image).insert(address + 8, u64::MAX);
        // Trace the chunk too: VERIFY must ignore these pointers in constrained replay,
        // while preserving its ordinary return-register write.
        let (executor, records) = execution::run(program, &[vec![7, 8, 9]]);
        assert_eq!(executor.exit_code(), 0);
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].syscall_events.len(), 3);
        let (event, access) = records[0].syscall_events[0];
        assert_eq!(event.syscall_code, SyscallCode::VERIFY_SP1_PROOF);
        assert_eq!((event.arg1, event.arg2), (key, values));
        match access.a {
            sp1_core_executor::events::MemoryRecordEnum::Write(write) => {
                assert_eq!(write.value, SyscallCode::VERIFY_SP1_PROOF as u64)
            }
            _ => panic!("VERIFY must retain its syscall result write"),
        }
        assert_eq!(
            executor.registers()[6],
            SyscallCode::VERIFY_SP1_PROOF as u64
        );
        assert_eq!(executor.get_memory_value(address).value, 0x090807);
        assert_eq!(executor.get_memory_value(address + 8).value, u64::MAX);
    }
}

#[test]
fn deferred_commit_replay_records_low32_and_syscall_air_requires_a_field_word() {
    use slop_algebra::PrimeField32;
    use sp1_core_executor::ExecutionRecord;
    use sp1_core_machine::syscall::instructions::SyscallInstrsChip;
    use sp1_hypercube::{air::MachineAir, debug_constraints, Chip};
    use sp1_primitives::{SP1Field, SP1GlobalContext};

    let modulus = u64::from(SP1Field::ORDER_U32);
    let slot = 3;
    let syscall = SyscallCode::COMMIT_DEFERRED_PROOFS;
    let chip = Chip::<SP1Field, _>::new(SyscallInstrsChip::<SupervisorMode>::default());
    for word in [modulus - 1, modulus, modulus + 1, u32::MAX.into(), 1 << 32] {
        let mut code = vec![];
        execution::syscall(&mut code, syscall, slot, word);
        code.push(Instruction::new(Opcode::ADDI, 6, 5, 0, false, true));
        execution::syscall(&mut code, SyscallCode::HALT, 0, 0);
        let (executor, records) = execution::run(Program::new(code, STACK_TOP, STACK_TOP), &[]);
        assert_eq!(executor.exit_code(), 0);
        assert_eq!(executor.registers()[6], syscall as u64);
        let [record] = records.as_slice() else {
            panic!("expected one shard for word {word}");
        };
        assert_eq!(record.syscall_events.len(), 2);
        let event = &record.syscall_events[0].0;
        assert_eq!(
            (event.syscall_code, event.arg1, event.arg2),
            (syscall, slot, word)
        );
        let mut public = record.public_values;
        let mut expected_digest = [0; 8];
        expected_digest[slot as usize] = word as u32;
        assert_eq!(public.deferred_proofs_digest, expected_digest);
        assert_eq!(public.commit_deferred_syscall, 1);

        // Give the public digest the field residue of the full operand so even the
        // noncanonical rows satisfy eval_commit's field equality. The operand range
        // constraint must still reject them. Only pass canonical u32s to to_vec.
        public.deferred_proofs_digest[slot as usize] = (word % modulus) as u32;
        let trace = chip.generate_trace(record, &mut ExecutionRecord::default());
        let failures =
            debug_constraints::<SP1GlobalContext, _>(&chip, None, &trace.into(), &public.to_vec());
        let failed_rows: Vec<_> = failures.into_iter().map(|(row, _, _)| row).collect();
        if word < modulus {
            assert!(
                failed_rows.is_empty(),
                "canonical word {word}: {failed_rows:?}"
            );
        } else {
            assert_eq!(
                failed_rows,
                [0],
                "only the deferred-commit row should fail for {word}"
            );
        }
    }
}

#[test]
fn default_release_status_policy_rejects_every_sampled_nonzero_exit() {
    use sp1_core_executor::StatusCode;
    assert!(StatusCode::SUCCESS.is_accepted_code(0));
    assert!(StatusCode::ANY.is_accepted_code(0));
    for code in [1, 2, 3, 65536, u32::MAX] {
        assert!(!StatusCode::ANY.is_accepted_code(code));
        assert!(!StatusCode::SUCCESS.is_accepted_code(code));
    }
    assert!(!StatusCode::PANIC.is_accepted_code(1));
    assert!(!StatusCode::INVALID_HINT.is_accepted_code(3));
}

#[test]
fn write_observes_unaligned_buffers_without_advancing_ram_or_x12() {
    use sp1_primitives::consts::fd::{FD_FP_INV, FD_HINT};

    let base = STACK_TOP + 4096;
    let destination = base + 32;
    for (descriptor, payload, expected) in [
        (FD_HINT, &[9, 7, 0, 5, 3, 1][..], &[9, 7, 0, 5, 3, 1][..]),
        // One-byte field element 2 modulo 5. The actual builtin returns its inverse 3.
        (FD_FP_INV, &[0, 0, 0, 1, 2, 5][..], &[3][..]),
        (FD_HINT, &[][..], &[][..]),
    ] {
        let mut code = Vec::new();
        execution::load_constant(&mut code, 12, payload.len() as u64);
        execution::syscall(
            &mut code,
            SyscallCode::WRITE,
            u64::from(descriptor),
            base + 7,
        );
        execution::syscall(
            &mut code,
            SyscallCode::HINT_READ,
            destination,
            expected.len() as u64,
        );
        execution::syscall(&mut code, SyscallCode::HALT, 0, 0);
        let mut program = Program::new(code, STACK_TOP, STACK_TOP);
        let mut input = [0xaa; 16];
        input[7..7 + payload.len()].copy_from_slice(payload);
        for (index, word) in input.chunks_exact(8).enumerate() {
            Arc::make_mut(&mut program.memory_image).insert(
                base + 8 * index as u64,
                u64::from_le_bytes(word.try_into().unwrap()),
            );
        }
        let (executor, records) = execution::run(program, &[]);
        assert_eq!(records.len(), 1);
        let record = &records[0];
        let (write, registers) = record.syscall_events[0];
        assert_eq!(write.syscall_code, SyscallCode::WRITE);
        assert_eq!((write.arg1, write.arg2), (u64::from(descriptor), base + 7));
        assert_eq!(
            (registers.op_a, registers.op_b, registers.op_c),
            (5, 10, 11)
        );
        let x12_assignment = record
            .addi_events
            .iter()
            .find(|(_, access)| access.op_a == 12)
            .unwrap();
        let x12 = record
            .cpu_local_memory_access
            .iter()
            .find(|event| event.addr == 12)
            .unwrap();
        assert_eq!(x12.final_mem_access, x12_assignment.1.a.current_record());
        for source_word in [base, base + 8] {
            assert!(record
                .cpu_local_memory_access
                .iter()
                .all(|event| event.addr != source_word));
            assert_eq!(executor.get_memory_value(source_word).clk, 0);
        }
        let mut result = [0; 8];
        result[..expected.len()].copy_from_slice(expected);
        assert_eq!(
            executor.get_memory_value(destination).value,
            u64::from_le_bytes(result)
        );
    }
}

fn commitment_guest(mut code: Vec<Instruction>) -> Vec<Instruction> {
    execution::syscall(&mut code, SyscallCode::COMMIT, 3, 0x1234_abcd);
    execution::syscall(&mut code, SyscallCode::COMMIT_DEFERRED_PROOFS, 7, 0x654321);
    execution::syscall(&mut code, SyscallCode::HALT, 0, 0);
    code
}

#[test]
fn core_commitment_records_match_lean_fixture() {
    use slop_algebra::PrimeField32;
    use sp1_hypercube::air::PublicValues;
    use sp1_primitives::SP1Field;

    let code = commitment_guest(Vec::new());
    let mut labels = vec![None; code.len()];
    let (_, records) = execution::run(Program::new(code, STACK_TOP, STACK_TOP), &[]);
    let [shard] = records.as_slice() else {
        panic!("expected one execution shard");
    };
    for (event, access) in &shard.syscall_events {
        let index = ((event.pc - STACK_TOP) / 4) as usize;
        labels[index] = Some([
            event.clk,
            event.pc,
            event.next_pc,
            event.syscall_code as u64,
            event.arg1,
            event.arg2,
            access.a.current_record().value,
        ]);
    }
    let empty = PublicValues::default();
    let initial = empty.initialize(STACK_TOP, false, None, None);
    let mut final_record = empty;
    final_record.update_finalized_state_from_public_values(&shard.public_values);
    let wire = [initial, shard.public_values, final_record].map(|record| {
        record
            .to_vec::<SP1Field>()
            .into_iter()
            .map(|x| x.as_canonical_u32())
            .collect::<Vec<_>>()
    });
    let observed = serde_json::json!({ "labels": labels, "records": wire });
    let expected: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/commitment-chain.json")).unwrap();
    assert_eq!(observed, expected);
}

fn global_guest_labels(record: &sp1_core_executor::ExecutionRecord) -> Vec<Option<[u64; 7]>> {
    let mut labels = vec![None; record.program.instructions.len()];
    for (e, access) in &record.syscall_events {
        labels[((e.pc - STACK_TOP) / 4) as usize] = Some([
            e.clk,
            e.pc,
            e.next_pc,
            e.syscall_code as u64,
            e.arg1,
            e.arg2,
            access.a.current_record().value,
        ]);
    }
    labels
}

fn global_record_json(record: &sp1_core_executor::ExecutionRecord) -> serde_json::Value {
    use slop_algebra::PrimeField32;
    use sp1_core_executor::ExecutionRecord;
    use sp1_core_machine::global::GlobalChip;
    use sp1_hypercube::{
        air::{MachineAir, MachineProgram},
        MachineRecord,
    };
    use sp1_primitives::SP1Field;

    // The Global AIR writes the septic sum into the record's shared digest. The
    // public_values field alone still contains its pre-trace placeholder.
    let _ = <GlobalChip as MachineAir<SP1Field>>::generate_trace(
        &GlobalChip,
        record,
        &mut ExecutionRecord::default(),
    );
    let initial =
        <Program as MachineProgram<SP1Field>>::initial_global_cumulative_sum(&record.program).0;
    let key: Vec<_> = initial
        .x
        .0
        .into_iter()
        .chain(initial.y.0)
        .map(|x| x.as_canonical_u32())
        .collect();
    let wire: Vec<_> = record
        .public_values::<SP1Field>()
        .iter()
        .map(|f| f.as_canonical_u32())
        .collect();
    let mut init = record.global_memory_initialize_events.clone();
    let mut fini = record.global_memory_finalize_events.clone();
    init.sort_by_key(|e| e.addr);
    fini.sort_by_key(|e| e.addr);
    let mut local: Vec<_> = record
        .get_local_mem_events()
        .map(|e| {
            [
                e.addr,
                e.initial_mem_access.value,
                e.initial_mem_access.timestamp,
                e.final_mem_access.value,
                e.final_mem_access.timestamp,
            ]
        })
        .collect();
    local.sort_unstable();
    serde_json::json!({
        "local": local,
        "wire": wire,
        "initialDigest": key,
        "init": init.iter().map(|e| [e.addr, e.value, e.timestamp]).collect::<Vec<_>>(),
        "fini": fini.iter().map(|e| [e.addr, e.value, e.timestamp]).collect::<Vec<_>>(),
    })
}

/// Trace both sides of a chosen retirement cut with the released splicing VM and tracer.
/// Emit the global inventory from the terminal registers of this partition.
fn split_guest_at(
    program: Arc<Program>,
    hint: u8,
    cut: u32,
) -> Vec<sp1_core_executor::ExecutionRecord> {
    use sp1_core_executor::{
        CompressedMemory, CompressedPages, ExecutionRecord, SP1CoreOpts, SplicedMinimalTrace,
        SplicingVM,
    };
    use sp1_core_machine::{executor::trace_chunk, riscv::RiscvAir};
    use sp1_primitives::SP1Field;

    let opts = SP1CoreOpts::default();
    let nonce = [3, 5, 7, 11];
    let mut executor = sp1_core_executor_runner::MinimalExecutorRunner::new(
        program.clone(),
        false,
        Some(65536),
        opts.memory_limit,
        2,
    );
    executor.with_input(&[hint]);
    let chunk = executor.try_execute_chunk().unwrap().unwrap();
    assert!(executor.try_execute_chunk().unwrap().is_none());
    let mut memory = CompressedMemory::new();
    let mut pages = CompressedPages::new();
    let mut vm = SplicingVM::<SupervisorMode>::new(
        &chunk,
        program.clone(),
        &mut memory,
        &mut pages,
        nonce,
        opts.clone(),
    );
    let initial_reads = vm.core.mem_reads.len();
    let mut first = SplicedMinimalTrace::new_full_trace(chunk.clone());
    for _ in 0..cut {
        assert!(!vm.execute_instruction().unwrap().is_done());
    }
    vm.core.register_refresh();
    let second = vm.splice(chunk.clone()).unwrap();
    first.set_last_clk(vm.core.clk());
    first.set_last_mem_reads_idx(initial_reads - vm.core.mem_reads.len());
    assert!(vm.execute().unwrap().is_done());
    let split = sp1_core_executor::SplitOpts::new(&opts, program.instructions.len(), false);
    let mut records: Vec<_> = [first, second]
        .into_iter()
        .enumerate()
        .map(|(i, chunk)| {
            let record = ExecutionRecord::new(program.clone(), nonce, opts.global_dependencies_opt);
            let (done, mut record, registers) =
                trace_chunk::<SP1Field>(program.clone(), opts.clone(), chunk, nonce, record)
                    .unwrap();
            assert_eq!(done, i == 1);
            if done {
                sp1_core_machine::utils::emit_globals(
                    &executor,
                    &mut record,
                    registers,
                    memory.is_set().into_iter().collect(),
                    pages.is_set().into_iter().collect(),
                );
                let mut deferred = record.defer(&opts.retained_events_presets);
                assert!(deferred.split(true, &mut record, true, &split).is_empty());
            }
            record
        })
        .collect();
    assert_eq!(records[0].cpu_event_count, cut);
    RiscvAir::<SP1Field>::machine().generate_dependencies(records.iter_mut(), None);
    records
}

/// Run the released verifier's partial group operation on the sums written by the Global chip.
fn assert_global_closure(records: &[sp1_core_executor::ExecutionRecord]) {
    use slop_algebra::AbstractField;
    use sp1_hypercube::{
        air::MachineProgram, septic_curve::SepticCurve, septic_digest::SepticDigest,
    };
    use sp1_primitives::SP1Field;

    let initial =
        <Program as MachineProgram<SP1Field>>::initial_global_cumulative_sum(&records[0].program);
    let sum = records.iter().try_fold(initial, |acc, record| {
        let raw = record.global_cumulative_sum.lock().unwrap().0;
        let point = SepticCurve::convert(raw, SP1Field::from_canonical_u32);
        assert!(point.check_on_point());
        acc.checked_add(SepticDigest(point))
    });
    assert_eq!(sum, Some(SepticDigest::zero()));
}

#[test]
fn public_record_timestamp_witnesses_and_padding_match_released_air() {
    use slop_algebra::AbstractField;
    use sp1_core_executor::ExecutionRecord;
    use sp1_hypercube::{DebugPublicValuesConstraintFolder, MachineRecord};
    use sp1_primitives::SP1Field;

    let fixture: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/public-output/core.json")).unwrap();
    let layout = if cfg!(feature = "mprotect") {
        "mprotect"
    } else {
        "base"
    };
    let data: Vec<u32> =
        serde_json::from_value(fixture["runs"][0]["packed"][0][layout].clone()).unwrap();
    let original: Vec<_> = data.into_iter().map(SP1Field::from_canonical_u32).collect();
    let folds_to_zero = |values: &[SP1Field]| {
        [7, 37].into_iter().all(|challenge| {
            let mut folder = DebugPublicValuesConstraintFolder::<SP1Field> {
                perm_challenges: (&SP1Field::zero(), &[]),
                alpha: SP1Field::from_canonical_u32(challenge),
                accumulator: SP1Field::zero(),
                public_values: values,
                interactions: vec![],
                _marker: Default::default(),
            };
            ExecutionRecord::eval_public_values(&mut folder);
            folder.accumulator == SP1Field::zero()
        })
    };
    assert_eq!(original.len(), 187);
    assert!(folds_to_zero(&original));
    let empty_start = if cfg!(feature = "mprotect") { 172 } else { 156 };
    for (index, expected) in [
        (121, false),
        (122, true),
        (123, false),
        (124, false),
        (148, true),
        (149, false),
        (empty_start, false),
        (186, true),
    ] {
        let mut changed = original.clone();
        changed[index] += SP1Field::one();
        assert_eq!(folds_to_zero(&changed), expected, "public field {index}");
    }
    #[cfg(feature = "mprotect")]
    {
        let mut handler = original;
        handler[152] = SP1Field::one();
        assert!(!folds_to_zero(&handler));
    }
}

#[test]
fn compiled_elf_public_outputs_match_lean() {
    use sp1_core_executor::SP1CoreOpts;
    use sp1_core_machine::{io::SP1Stdin, utils::generate_records};
    use sp1_primitives::SP1Field;

    let fixture: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/public-output/core.json")).unwrap();
    let elf: Vec<u8> = serde_json::from_value(fixture["elf"].clone()).unwrap();
    let program = Arc::new(Program::from(&elf).unwrap());
    let runs = fixture["runs"].as_array().unwrap();
    assert_eq!(runs.len(), 2);
    let layout = if cfg!(feature = "mprotect") {
        "mprotect"
    } else {
        "base"
    };
    for (hint, run) in [0u8, 1].into_iter().zip(runs) {
        assert_eq!(run["hint"], hint);
        let (executor, _) = execution::run((*program).clone(), &[vec![hint]]);
        assert_eq!(executor.public_values_stream(), &[b'A' + hint]);
        assert_eq!(
            serde_json::json!(executor.public_values_stream()),
            run["output"]
        );
        let mut stdin = SP1Stdin::new();
        stdin.write_slice(&[hint]);
        let opts = SP1CoreOpts {
            minimal_trace_chunk_threshold: 65536,
            ..Default::default()
        };
        let (packed, cycles) =
            generate_records::<SP1Field>(program.clone(), stdin, opts, [3, 5, 7, 11]).unwrap();
        assert_eq!(cycles, executor.global_clk());
        assert_eq!(packed.len(), 1);
        let split = split_guest_at(program.clone(), hint, 16);
        for (name, records) in [("packed", &packed), ("split", &split)] {
            let rows = run[name].as_array().unwrap();
            assert_eq!(records.len(), rows.len());
            for (record, row) in records.iter().zip(rows) {
                let actual = global_record_json(record);
                assert_eq!(
                    record.cpu_event_count,
                    row["events"].as_u64().unwrap() as u32
                );
                assert_eq!(actual["wire"], row[layout]);
                assert_eq!(actual["local"], row["local"]);
                assert_eq!(actual["init"], row["init"]);
                assert_eq!(actual["fini"], row["fini"]);
                assert_eq!(actual["initialDigest"], fixture["initialDigest"]);
            }
            assert_global_closure(records);
        }
    }
}

#[test]
fn program_setup_matches_lean_fixture() {
    use slop_algebra::PrimeField32;
    use sp1_hypercube::air::MachineProgram;
    use sp1_primitives::SP1Field;

    let input: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/program-setup.json")).unwrap();
    let mut program = Program::new(commitment_guest(vec![]), STACK_TOP, STACK_TOP);
    let address = input["address"].as_u64().unwrap();
    let word = input["word"].as_u64().unwrap();
    let page = input["page"].as_u64().unwrap();
    let mask = u8::try_from(input["mask"].as_u64().unwrap()).unwrap();
    Arc::make_mut(&mut program.memory_image).insert(address, word);
    program.page_prot_image.insert(page, mask);
    for (enabled, field) in [(false, "wordOnly"), (true, "withPage")] {
        program.enable_untrusted_programs = enabled;
        let point =
            <Program as MachineProgram<SP1Field>>::initial_global_cumulative_sum(&program).0;
        let digest: Vec<_> = point
            .x
            .0
            .into_iter()
            .chain(point.y.0)
            .map(|x| x.as_canonical_u32())
            .collect();
        assert_eq!(serde_json::json!(digest), input[field]);
    }
}

#[test]
fn core_global_memory_matches_lean_fixture() {
    use sp1_core_executor::{ExecutionRecord, SP1CoreOpts, SplitOpts};
    use sp1_core_machine::{io::SP1Stdin, riscv::RiscvAir, utils::generate_records};
    use sp1_primitives::SP1Field;

    let mut code = Vec::new();
    execution::load_constant(&mut code, 1, 0x123400);
    execution::load_constant(&mut code, 2, 90);
    code.push(Instruction::new(Opcode::SD, 2, 1, 0, false, true));
    code.push(Instruction::new(Opcode::LD, 3, 1, 0, false, true));
    let program = Arc::new(Program::new(commitment_guest(code), STACK_TOP, STACK_TOP));
    let opts = SP1CoreOpts {
        minimal_trace_chunk_threshold: 65536,
        trace_chunk_slots: 2,
        ..Default::default()
    };
    let nonce = [3, 5, 7, 11];
    let (mut packed, _) =
        generate_records::<SP1Field>(program.clone(), SP1Stdin::new(), opts.clone(), nonce)
            .unwrap();
    assert_eq!(packed.len(), 1);
    let packed = packed.pop().unwrap();
    let labels = global_guest_labels(&packed);

    // Repartition the very same globally emitted events with the released splitter. Keep
    // the execution record from before dependency generation, so every count is tallied once.
    let (_, mut cpu) = execution::run_with_nonce((*program).clone(), &[], nonce);
    assert_eq!(cpu.len(), 1);
    let mut cpu = cpu.pop().unwrap();
    let mut deferred = ExecutionRecord::new(program.clone(), nonce, opts.global_dependencies_opt);
    deferred.global_memory_initialize_events = packed.global_memory_initialize_events.clone();
    deferred.global_memory_finalize_events = packed.global_memory_finalize_events.clone();
    let mut split = SplitOpts::new(&opts, program.instructions.len(), false);
    split.memory = 2;
    let tail = deferred.split(true, &mut cpu, false, &split);
    assert!(tail.len() > 1);
    let mut split = vec![cpu];
    split.extend(tail);
    RiscvAir::<SP1Field>::machine().generate_dependencies(split.iter_mut(), None);

    let expected: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/global-memory-chain.json")).unwrap();
    assert_eq!(serde_json::json!(labels), expected["labels"]);
    let layout = if cfg!(feature = "mprotect") {
        "mprotect"
    } else {
        "base"
    };
    for (name, records) in [
        ("packed", std::slice::from_ref(&packed)),
        ("split", split.as_slice()),
    ] {
        let rows = expected[name].as_array().unwrap();
        assert_eq!(records.len(), rows.len());
        for (record, row) in records.iter().zip(rows) {
            let actual = global_record_json(record);
            assert_eq!(actual["initialDigest"], expected["initialDigest"]);
            assert_eq!(actual["wire"], row[layout]);
            assert_eq!(actual["init"], row["init"]);
            assert_eq!(actual["fini"], row["fini"]);
        }
        assert_global_closure(records);
    }
}

#[cfg(feature = "mprotect")]
#[test]
fn core_global_pages_match_lean_fixture() {
    use slop_algebra::PrimeField32;
    use sp1_core_executor::{
        events::PageProtInitializeFinalizeEvent as Page, ExecutionRecord, SP1CoreOpts, SplitOpts,
    };
    use sp1_core_machine::riscv::RiscvAir;
    use sp1_primitives::{consts::DEFAULT_PAGE_PROT, SP1Field};

    let mut program = Program::new(commitment_guest(vec![]), STACK_TOP, STACK_TOP);
    program.enable_untrusted_programs = true;
    let program = Arc::new(program);
    let opts = SP1CoreOpts::default();
    let mut cpu = ExecutionRecord::new(program.clone(), [1; 4], opts.global_dependencies_opt);
    let mut deferred = ExecutionRecord::new(program, [1; 4], opts.global_dependencies_opt);
    for (key, protection, timestamp) in [(0x12345679b, 5, 82), (0x123456789, 4, 74)] {
        deferred
            .global_page_prot_initialize_events
            .push(Page::initialize(key, DEFAULT_PAGE_PROT));
        deferred.global_page_prot_finalize_events.push(Page {
            page_idx: key,
            page_prot: protection,
            timestamp,
        });
    }
    let mut opts = SplitOpts::new(&opts, cpu.program.instructions.len(), true);
    opts.page_prot = 1;
    let mut shards = deferred.split(true, &mut cpu, false, &opts);
    assert_eq!(shards.len(), 2);
    RiscvAir::<SP1Field>::machine().generate_dependencies(
        shards.iter_mut(),
        Some(&["PageProtGlobalInit".into(), "PageProtGlobalFinalize".into()]),
    );
    let rows = |events: &[Page]| {
        events
            .iter()
            .map(|e| [e.page_idx, e.page_prot.into(), e.timestamp])
            .collect::<Vec<_>>()
    };
    let actual = shards.iter().map(|s| {
        let wire = s.public_values.to_vec::<SP1Field>().iter().map(|f| f.as_canonical_u32()).collect::<Vec<_>>();
        serde_json::json!({"wire": wire, "init": rows(&s.global_page_prot_initialize_events), "fini": rows(&s.global_page_prot_finalize_events)})
    }).collect::<Vec<_>>();
    let expected: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/global-page-records.json")).unwrap();
    assert_eq!(serde_json::json!(actual), expected);
}

#[test]
fn hint_only_and_reloaded_words_match_lean_finalizers() {
    use sp1_core_executor::SP1CoreOpts;
    use sp1_core_machine::{io::SP1Stdin, utils::generate_records};
    use sp1_primitives::SP1Field;

    let address = 0x120000;
    let prefix = vec![
        Instruction::new(Opcode::LUI, 10, address, 0, true, true),
        Instruction::new(Opcode::ADDI, 11, 0, 9, false, true),
        Instruction::new(
            Opcode::ADDI,
            5,
            0,
            SyscallCode::HINT_READ as u64,
            false,
            true,
        ),
        Instruction::new(Opcode::ECALL, 5, 10, 11, false, false),
        Instruction::new(Opcode::LD, 3, 10, 8, false, true),
    ];
    let program = Arc::new(Program::new(commitment_guest(prefix), STACK_TOP, STACK_TOP));
    let mut stdin = SP1Stdin::new();
    stdin.write_slice(&[1, 2, 3, 4, 5, 6, 7, 8, 9]);
    let opts = SP1CoreOpts {
        minimal_trace_chunk_threshold: 65536,
        trace_chunk_slots: 2,
        ..Default::default()
    };
    let (records, _) = generate_records::<SP1Field>(program, stdin, opts, [3, 5, 7, 11]).unwrap();
    assert_eq!(records.len(), 1);
    let record = &records[0];
    let finals = &record.global_memory_finalize_events;
    assert!(finals
        .iter()
        .any(|e| e.addr == address && e.value == 0x0807060504030201 && e.timestamp == 0));
    assert!(finals
        .iter()
        .any(|e| e.addr == address + 8 && e.value == 9 && e.timestamp > 0));
    let expected: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/global-hint-chain.json")).unwrap();
    assert_eq!(
        serde_json::json!(global_guest_labels(record)),
        expected["labels"]
    );
    let actual = global_record_json(record);
    assert_global_closure(std::slice::from_ref(record));
    assert_eq!(actual["initialDigest"], expected["initialDigest"]);
    let expected = &expected["packed"][0];
    let layout = if cfg!(feature = "mprotect") {
        "mprotect"
    } else {
        "base"
    };
    assert_eq!(actual["wire"], expected[layout]);
    assert_eq!(actual["init"], expected["init"]);
    assert_eq!(actual["fini"], expected["fini"]);
}

#[test]
fn elf_and_hint_global_inventory_matches_lean() {
    use sp1_core_executor::SP1CoreOpts;
    use sp1_core_machine::{io::SP1Stdin, utils::generate_records};
    use sp1_primitives::SP1Field;

    let expected: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/global-elf-inventory.json")).unwrap();
    let rom: Vec<u32> = serde_json::from_value(expected["rom"].clone()).unwrap();
    let data: Vec<u8> = serde_json::from_value(expected["data"].clone()).unwrap();
    let size = expected["dataSize"].as_u64().unwrap() as usize;
    let hints: Vec<Vec<u8>> = serde_json::from_value(expected["hints"].clone()).unwrap();
    let elf: Vec<u8> = serde_json::from_value(expected["elf"].clone()).unwrap();
    assert_eq!(elf, elf_with_zero_fill(&rom, &data, size));
    let program = Arc::new(Program::from(&elf).unwrap());
    let mut stdin = SP1Stdin::new();
    for hint in hints {
        stdin.write_slice(&hint);
    }
    let opts = SP1CoreOpts {
        minimal_trace_chunk_threshold: 65536,
        trace_chunk_slots: 2,
        ..Default::default()
    };
    let (records, _) = generate_records::<SP1Field>(program, stdin, opts, [3, 5, 7, 11]).unwrap();
    assert_eq!(records.len(), 1);
    let record = &records[0];
    let emitted = global_record_json(record);
    assert_global_closure(&records);
    assert!(record
        .global_memory_finalize_events
        .iter()
        .any(|e| e.addr == STACK_TOP + 4112 && e.value == 0 && e.timestamp == 0));
    assert!(record
        .global_memory_finalize_events
        .iter()
        .any(|e| e.addr == 0x120008 && e.value != 0 && e.timestamp == 0));
    assert!(record
        .global_memory_finalize_events
        .iter()
        .all(|e| e.addr != 0x120010));
    assert_eq!(
        serde_json::json!(global_guest_labels(record)),
        expected["labels"]
    );
    let row = &expected["packed"][0];
    let layout = if cfg!(feature = "mprotect") {
        "mprotect"
    } else {
        "base"
    };
    assert_eq!(emitted["initialDigest"], expected["initialDigest"]);
    assert_eq!(emitted["wire"], row[layout]);
    assert_eq!(emitted["init"], row["init"]);
    assert_eq!(emitted["fini"], row["fini"]);
}

#[path = "support/preprocessing.rs"]
mod preprocessing;

#[test]
fn supervisor_key_and_basefold_openings_match_lean() {
    let guest: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/public-output/core.json")).unwrap();
    let elf: Vec<u8> = serde_json::from_value(guest["elf"].clone()).unwrap();
    let expected: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/public-output/key.json")).unwrap();
    assert_eq!(preprocessing::reference(&elf), expected);
}

#[test]
fn supervisor_trap_symbol_selects_key_slots() {
    use slop_algebra::PrimeField32;
    use sp1_hypercube::air::MachineProgram;

    let guest: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/public-output/core.json")).unwrap();
    let mut elf: Vec<u8> = serde_json::from_value(guest["elf"].clone()).unwrap();
    let symbol = b"__SUCCINCT_TRAP_CONTEXT\0";
    // Reuse the first file symbol's longer name and its existing table entry.
    assert_eq!(&elf[456..460], &1u32.to_le_bytes());
    elf[714..714 + symbol.len()].copy_from_slice(symbol);
    let address = 0x1234_5678_fff0u64;
    elf[464..472].copy_from_slice(&address.to_le_bytes());
    let program = Program::from(&elf).unwrap();
    assert_eq!(program.trap_context, Some(address));
    let config = <Program as MachineProgram<sp1_primitives::SP1Field>>::untrusted_config(&program);
    assert_eq!(config.enable_untrusted_programs.as_canonical_u32(), 0);
    #[cfg(feature = "mprotect")]
    {
        assert_eq!(config.enable_trap_handler.as_canonical_u32(), 1);
        assert_eq!(
            config
                .trap_context
                .map(|limbs| limbs.map(|f| f.as_canonical_u32())),
            [
                [0xfff0, 0x5678, 0x1234],
                [0xfff8, 0x5678, 0x1234],
                [0, 0x5679, 0x1234]
            ]
        );
    }
}

#[test]
fn unshaped_program_padding_repeats_the_first_row_through_row_96() {
    use sp1_core_machine::program::ProgramChip;
    use sp1_hypercube::air::MachineAir;
    use sp1_primitives::SP1Field;

    let code = vec![0x13; 65];
    let program = Program::from(&elf_with_zero_fill(&code, &[], 0)).unwrap();
    let table = <ProgramChip as MachineAir<SP1Field>>::generate_preprocessed_trace(
        &ProgramChip::new(),
        &program,
    )
    .unwrap();
    assert_eq!(table.width, 16);
    assert_eq!(table.values.len(), 96 * table.width);
    let rows = table.values.chunks_exact(table.width).collect::<Vec<_>>();
    assert_ne!(rows[64], rows[0]);
    assert!(rows[65..].iter().all(|row| *row == rows[0]));
}
