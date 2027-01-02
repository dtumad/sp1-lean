# Follow an ADDI row into a Plonky3 proof

At address `0x1002c`, the guest executes `addi x5, x0, 241`. The next
instruction is `ecall`. Register `x5` now selects `HINT_READ`, which reads the
two bytes the guest will write to its public output. The
[example](../rust/sp1-comparison/examples/addi_to_plonky3.rs) follows that
one row through Clean's generated Rust, proves the trace containing it, and
tries the same proof against an incorrect final PC.

## Run it

From the repository root, use the [full validation prerequisites](contributing.md#full-validation),
Rust 1.95 and a native build toolchain including Clang. Linux runs use GNU
`/usr/bin/time` for resource measurements. On a fresh checkout
prepare the pinned Sail model and Lean dependencies first.

```sh
python3 scripts/prepare_sail.py
lake env git -C .lake/packages/VCVio submodule update --init --depth 1
lake exe cache get
```

Build just the exporter and run its payload group. This uses one Cargo build
job and the same comparison profile as CI. A cold Rust build can take a while.

```sh
python3 scripts/run_bounded.py build ensembleExport
CARGO_BUILD_JOBS=1 python3 scripts/run_bounded.py --expect 'PASS: ensemble export all' \
  run python3 scripts/check_ensemble_export.py --no-build \
  --configuration default --group assembly_payload_export
```

The runner generates the AIR and reference data twice, checks both inventories
byte for byte, runs the four payload comparisons and then runs the example.
Look for these lines near the end of the output.

```text
0x1002c  addi x5, x0, 241  (26 input cells, 30 row cells)  x5 = [241, 0, 0, 0]
SP1State Pull [0, 841, 44, 1, 0]
SP1State Push [0, 849, 48, 1, 0]
15 zero constraint evaluations, 20 interactions on this row, all channels balanced
Plonky3 verified 130 tables, 1313 rows and 58 public header cells
Same proof with final PC advanced by 4 rejected
```

## What the example checks

1. **Find the instruction.** The [Lean guest](../SP1CleanTest/Alignment/Support/BoundaryPayloadExport.lean)
   starts at `0x10000` with one hint `[42, 7]`. Its recorded branch skips
   `EXIT_UNCONSTRAINED`. It retires 27 instructions, exercises all eight
   inline calls and halts with exit code zero. The example uses the
   [reviewed inventory](../rust/sp1-comparison/inventory/coverage.json) to
   locate the ADDI table and finds exactly one active row with PC limbs
   `[44, 1, 0]`. The guest words here are `0x0f100293` and `0x00000073`.
2. **Recompute the row.** Clean's emitted `complete_row` receives only the
   26 input cells. Its four output limbs must agree with Lean's witness and
   encode 241. All 15 local constraint evaluations must vanish. The two
   `SP1State` messages advance the clock from 841 to 849 and the PC to
   `0x10030`. The example checks signed channel balance across the whole
   assembly, including verifier contributions.
3. **Check the statement.** The [shared adapter](../rust/sp1-comparison/tests/support/assembly.rs)
   checks every verifier-fixed cell and extracts the committed columns.
   The example gives Clean's Plonky3 backend the table heights and the public
   header, then verifies the proof with a fresh key. Changing only the
   `final_pc0` cell by four must make verification fail.

## What this establishes

The [companion test](../rust/sp1-comparison/tests/assembly_payload_export.rs)
runs an independently written guest on the pinned SP1 executor. It checks
syscall observations, endpoints, commitments, registers, the RAM word
`0x072a` and the output `[42, 7]`. A separate mixed fixture preserves a
counterexample where the stock hook rejects a two-byte request.

Lean's [native compiler](../SP1Clean/Export/NativeShardRealization.lean)
supplies the full witness. Rust recomputes the selected row. The program,
heights and header are visible to this verifier. This is a finite comparison
using [test FRI parameters](../rust/sp1-comparison/tests/support/backend.rs).
It gives no general proof of Rust lowering, recursive proof verification,
SDK equivalence or deployment security.

The [machine-to-tables guide](machine-tables.md) covers a separate Lean
result. It follows PolyFun traces through Clean to the ArkLib ELF relation
with a public layout, polynomial constraints and exact channel balance.
The example above exercises Clean's Rust backend directly.
