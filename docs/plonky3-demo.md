# From one ADDI row to a Plonky3 proof

At PC `0x10004`, this guest executes `addi x5, x0, 241` (instruction word `0x0f100293`). Follow its four result limbs from Lean through the emitted Rust into a Plonky3 proof of the 13-event execution. [Guest program](../SP1CleanTest/Alignment/Core/SparseQueueRows.lean#L9-L15) · [Runnable Rust example](../rust/sp1-comparison/examples/addi_to_plonky3.rs) · [Download the raw CI export](https://github.com/dtumad/sp1-lean/actions/runs/46718688257/artifacts/15533319151)

![23-second replay of the Lean ADDI circuit, its generated Rust and the real Plonky3 run. Verification succeeds for the original final PC and fails for a different final PC.](assets/addi-to-plonky3.gif)

## What gets extracted?

The Lean chip gives the prover a way to compute the four result limbs and gives the verifier an arithmetic assertion to check. These two lines are adjacent in the circuit. [ADDI circuit](../SP1Clean/Native/Chips/AddiChip/Defs.lean#L32-L44)

```lean
  let value ← witnessVectorIR 4 (AddOperation.populateIR input.op_b_val input.op_c_val)
  assertion AddOperation.circuit ⟨input.op_b_val, input.op_c_val, { value := value }, input.is_real⟩
```

Clean lowers the assembly to Rust modules. Separately, the Lean execution compiler runs on the event tape and supplies the concrete rows. You can open both outputs. [Exporter producing both files](../SP1CleanTest/Alignment/Support/BoundaryPayloadExport.lean#L18-L30)

| File in the export | What to inspect |
|---|---|
| `installed_complete_payload.rs` | Table 8 aliases `shared_component_231`. The `clean_backend::ensemble!` macro gives Rust an `Ensemble` type implementing `Program` and `GeneratedAirSpec` for all 130 components and 58 public field elements. |
| `shared_component_231.rs` | The ADDI module. `complete` fills witness columns, `constraints` returns polynomials that must vanish, and `interactions` gives the channel, direction, multiplicity and payload of each message. |
| `installed_complete_payload.reference.json` | `witness.tables[8][0]` is the ADDI row. The file also contains the public header and the physical interaction ledger. |

The **raw Rust** declares the chip widths and writes the low result limb as follows.

```rust
pub const NAME: &str = "sp1.native.addi";
pub const INPUT_WIDTH: usize = 26;
pub const WIDTH: usize = 30;
```

```rust
output.push(F::from_u64(safe_rem(((row.get(16).copied().unwrap_or(F::ZERO)).canonical_u64()).wrapping_add((row.get(22).copied().unwrap_or(F::ZERO)).canonical_u64()), 65536u64)));
```

Cells 16 and 22 contain `0` and `241`. That line computes their sum modulo `65536`. After the other three limb writes, cells 26–29 hold `[241, 0, 0, 0]`.

On the verifier side, the first expression in `constraints<E>` is the Boolean check on the active flag. One entry in `interactions<E>` pulls the incoming CPU state. These are excerpts from the same file, with the interaction wrapped for readability.

```rust
(row[0].clone() * (row[0].clone() + (-E::from_u64(1u64) * E::from_u64(1u64))))
```

```rust
Interaction {
    channel: "SP1State", direction: Direction::Pull, multiplicity: row[0].clone(),
    message: vec![row[1].clone(), (row[3].clone() + (row[2].clone() * E::from_u64(65536u64))),
                  row[4].clone(), row[5].clone(), row[6].clone()]
}
```

The pull `[0, 265, 4, 1, 0]` gives clock 265 and PC `0x10004`. The push `[0, 273, 8, 1, 0]` advances eight ticks and four bytes. Balancing those messages ties this addition to the preceding and following instructions.

## Where Rust plugs in

The crate compiles the generated modules with `include!`. The generic `E` lets the same constraint and message code run on concrete field values or on Plonky3 builder expressions. Clean's `Air::eval` rebuilds the row from fixed and committed columns, calls `builder.assert_zero` on each constraint, and passes each signed message to `builder.push_interaction`. The example calls the emitted row completion on the 26 input cells, checks it against Lean's row, then proves the enclosing **130-table** execution. [Rust import](../rust/sp1-comparison/src/lib.rs) · [Plonky3 builder adapter](https://github.com/Verified-zkEVM/clean/blob/f8a4194c604488cb732024890aebd083968222ab/backends/plonky3/src/generated_air.rs#L467-L505)

```rust
let statement = GeneratedEnsemble::<F, Ensemble>::new(&heights, 1).unwrap();
let mut prover_key = EnsembleKey::new(backend::config_with_log_blowup(4), 1).unwrap();
let proof = prover_key.prove(&statement, traces, &header).unwrap();
let verifier_key = EnsembleKey::new(backend::config_with_log_blowup(4), 1).unwrap();
verifier_key.verify(&statement, &proof, &header).unwrap();
```

**For an SP1 Core port**, start with the test that takes an SP1 execution record, generates the SP1 v6.10.0 `AddiChip<SupervisorMode>` trace, and maps its columns into Clean order. It evaluates both AIRs on those rows and compares their messages. The Core integration points are `MachineAir::generate_trace_into` for event-to-row layout, `generate_dependencies` for lookup events, and `Air::eval` for the SLOP builder. The existing comparison maps State with the same sign on both sides and reverses Byte, Memory and Program. [Released ADDI](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/machine/src/alu/add_sub/addi.rs#L64-L100) · [ADDI comparison](../rust/sp1-comparison/tests/instruction_export.rs#L1402-L1431) · [Channel mapping](../rust/sp1-comparison/tests/support/export.rs#L62-L99)

Lean proves the native AIR's execution relation. The demo exercises the emitted Rust with Plonky3's test FRI parameters. Correctness of the lowering and security of a deployed prover are separate claims. [Native theorem](../SP1Clean/Export/NativeShardRealization.lean#L63-L86)

## Run it

From this demo branch, with Rust 1.95, set the directory Cargo will read at compile time. To skip the Lean build, unpack the [verified raw export](https://github.com/dtumad/sp1-lean/actions/runs/46718688257/artifacts/15533319151) there. GitHub requires sign-in and retains this particular download through December 15, 2026.

```sh
git clone --branch dtumad/plonky3-export-demo --single-branch https://github.com/dtumad/sp1-lean.git
cd sp1-lean
export CLEAN_ENSEMBLE_EXPORT_DIR="$PWD/.lake/plonky3-demo"
gh run download 46718688257 -R dtumad/sp1-lean \
  -n ensemble-verified-46718688257 -D "$CLEAN_ENSEMBLE_EXPORT_DIR"
```

<details>
<summary>Regenerate the same Rust and witness from Lean</summary>

With elan installed, run these commands in the checkout above in place of the download. See the [build prerequisites](contributing.md).

```sh
python3 scripts/prepare_sail.py
lake build --wfail --iofail ensembleExport
ENSEMBLE_EXPORT_OUT="$CLEAN_ENSEMBLE_EXPORT_DIR" .lake/build/bin/ensembleExport
```

</details>

```sh
cargo run --locked --release --manifest-path rust/sp1-comparison/Cargo.toml \
  --config profile.release.package.sp1-clean-comparison.opt-level=0 \
  --no-default-features --features assembly-export --example addi_to_plonky3
```

The example prints its check results from the actual proof run.

```text
sp1.native.addi: 26 input cells -> 30 row cells; 0 + 241 -> [241, 0, 0, 0] (16-bit limbs)
ADDI row: 15 zero constraint evaluations, 20 interaction occurrences
Plonky3 verified: 130 tables, 1112 rows, 58 public header cells
Same proof with final PC advanced by 4: rejected
```
