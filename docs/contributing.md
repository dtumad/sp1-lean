# Contributing

Install Git and use `elan` to select the Lean version in [lean-toolchain](../lean-toolchain).
The Python wrappers support Linux and macOS. The examples use `elan run` to select that toolchain.
`lake build` builds the Lean-only libraries and `lake test` runs the corresponding Lean checks.

| Entry point | Inputs beyond Lean packages |
|---|---|
| `SP1Lean`, `ToClean`, `SP1ToMathlib`, `SP1LeanTest` | None |
| `CleanArkLibTest.Counter` and `CleanArkLibTest.Memory` in `backends/arklib` | None |
| `SP1Core`, `SP1Clean`, `BootTables`, `BootR1CS` | Fingerprinted generated LeanRV64D sources |
| `bootFixtures` | Generated LeanRV64D sources and the VCVio native libraries |
| Build `SP1CleanTest` and `sp1Checks` | The model and, for the executable, VCVio native libraries |
| Run the `smoke` and `stock` suites | Checked-in Rust comparison data |
| Rust, WASM and generator comparisons | The corresponding external toolchains |

In [the standalone package](../backends/arklib/lakefile.toml), build `CleanArkLib`
and `CleanArkLibTest` to check the adapter and its tests. Lake follows their imports
into `ToClean` and `SP1ToMathlib`. Request `CleanVerifierSources` explicitly only
to build both shared libraries in full.

For imports in a Lean file, see [Choosing a Lean import](architecture.md#choosing-a-lean-import).
The [default index check](../scripts/check_lean_default.py) follows transitive imports.
After changing dependencies, run `python3 scripts/check_lean_default.py --write` and review
the changes. Only the highest modules in each independent branch need a direct import.
Keep fixture readers in `SP1CleanTest/Integration`. Lean proofs about backend mathematics
belong with the proofs even when external executables also exercise those backends.

## Full validation

Install Python 3.9 or newer for the scripts.
Lake resolves the checked-in dependency graph. The example runners require prepared dependency
checkouts and never download or update them implicitly.
Prepare the generated Sail sources first; a cold checkout needs the
[Sail generator prerequisites](agents/sail-model-provenance.md), while a verified cache avoids regeneration.
Lake does not check freshness after a provenance change. Use `python3 scripts/prepare_sail.py --check`
to verify an existing tree offline, then rerun preparation if the check fails.

```sh
python3 scripts/prepare_sail.py
lake env git -C .lake/packages/VCVio submodule update --init --depth 1
lake exe cache get
python3 scripts/run_bounded.py build LeanRV64D SP1Core ToClean SP1ToMathlib SP1CoreTest SP1Clean BootTables BootR1CS CleanArkLib.CommittedCounter CleanArkLib.CommittedSlots CleanArkLib.CommittedMemory CleanArkLib.NeutralBalance SP1CleanTest sp1Checks bootFixtures backendGadgets ensembleExport
python3 scripts/run_bounded.py run lake lint -- --no-build
python3 scripts/run_bounded.py run scripts/run_audit.sh
python3 scripts/run_bounded.py run python3 scripts/check_examples.py --no-build
python3 scripts/run_bounded.py run python3 scripts/check_native.py --report .lake/native.json
```

Building `bootFixtures` compiles the generator. To test changes to the circuits or
the backend, [regenerate and compare the three boot fixtures](export.md#reproducing-the-boot-fixtures).

Lake links VCVio's native libraries into the executable targets. The submodule command checks out
the revisions recorded by the pinned VCVio package. On Linux, install Clang for these targets.
CI and the bounded build put Clang on the build path as `cc` because GCC diagnoses the explicit
void casts in VCVio's ML-KEM and ML-DSA wrappers. The full build adds the machine
and alignment proofs and both boot backends. The test tree is the only
home of `native_decide` and `bv_decide`. Warnings and stray info diagnostics fail the build.

### Retiring lint exceptions

After a full build, run
`python3 scripts/run_bounded.py run scripts/update_nolints.sh --check`
when changing lint exemptions. This runs the environment linter on all three
configured roots and reports stale entries without changing the checkout.
Omit `--check` to remove those entries, then review the deletions in
[`scripts/nolints.json`](../scripts/nolints.json). New findings, missing build
outputs and incomplete runs stop the refresh. The regular lint gate already
checks new findings, so this extra pass is only useful for maintaining the list.

## Choose a validation run

On a shared machine, use the [bounded runner](../scripts/run_bounded.py) for one job at a time.
It locks the common Git directory across worktrees and samples the child process group every
200 ms. A short spike can escape sampling.

| Mode | macOS physical footprint | Linux summed RSS | Timeout |
|---|---:|---:|---:|
| Scratch proof | 4 GiB | 12 GiB | 10 minutes |
| Lake build | 4 GiB | 18 GiB | 5 hours |
| Other commands, including lint and Rust | 12 GiB | 18 GiB | 30 minutes |

Linux counts shared mappings in each process. The macOS defaults leave space for
other sessions. Environment lint and paired Rust builds need a larger budget than
individual Lean targets. Set `--gib` before the mode to override the default up to
12 GiB for scratch or 18 GiB for build and run. Investigate runaway elaboration
before increasing a limit. The history records both the chosen limit and sampled peak.

A cold build uses one Lake thread. A second is allowed when the largest process sampled in prior
builds leaves room for two such workers plus 1 GiB. Set `LEAN_NUM_THREADS=1` or
`CARGO_BUILD_JOBS=1` to keep either tool at one worker. The package controls Lean child threads.
Records go to `.lake/bounded/runs.jsonl`. The runner never targets an editor or another session.

```sh
python3 scripts/run_bounded.py build ToClean.Air.EnsembleCheck
(cd backends/arklib && python3 ../../scripts/run_bounded.py build CleanArkLibTest.Counter CleanArkLibTest.Memory)
python3 scripts/run_bounded.py --lib ToClean scratch .lake/dev/probe.lean
python3 scripts/run_bounded.py build sp1Checks
python3 scripts/run_bounded.py run python3 scripts/check_native.py smoke boot
python3 scripts/run_bounded.py run .lake/build/bin/sp1Checks --case BootExecution.zero-hint
```

Build imported modules before running a scratch file. A scratch run requires a fresh object
file. With `--lib` it also rejects warnings. Use `--expect` before `run` for a command that needs a completion marker. Build and
native validation already check their expected outputs. The [case inventory](../scripts/native_checks.json)
is reviewed separately from the compiled driver. A run with no suite arguments executes all four
regular suites. The full ELF key is an explicit extra check.

| Trigger | Required checks |
|---|---|
| Documentation only | Source guards, inventory and tooling tests |
| Code PR or main push | Guards, all proof and test modules under strict flags, environment lint, compiled trust and contract audit, native smoke cases |
| Affected imports on either revision | Corresponding boot, boundary and stock suites, examples, backend fixtures, ArkLib, Rust inventory and deterministic export comparisons |
| Unknown scope, pins, workflows, weekly run or full dispatch | Every integration including the Rust matrix and Sail regeneration |
| Release dispatch | Fresh project and native builds, exhaustive checks, full stock ELF key and [committed ELF replay](committed-boot.md) |
| Default manual run or ci-testing push | Guards, core build, core tests and core lint |

`validate-pr` checks job conclusions against the [selected scope](../scripts/ci/validation.py).
The standalone ArkLib job follows the two adapter libraries, their tests and
the fixture checker on both revisions. It also runs on fixture and gadget changes.
Pure SP1 boot proofs stay in the root build and audit.

A missing or unexpectedly skipped job fails. The Rust matrix also needs a receipt for every
configuration and group at this revision. `build-full` certifies only exhaustive runs. The
weekly run discards project outputs. A release rehearsal also skips native object restores.
The native timing report includes `StockPreprocessing.full_elf_key` only on a release run.
Its time includes the entire driver invocation. The smoke suite checks the compact
example, authenticated openings from the [released guest](examples.md) and five
[commitment-chain comparisons](../SP1CleanTest/Integration/StockCommitmentChain.lean).
The driver reads [released JSON](../rust/sp1-comparison/tests/fixtures) only when
the selected case runs. After editing a data file, rerun the relevant suite with
`python3 scripts/run_bounded.py run python3 scripts/check_native.py smoke stock`.
Lake tracks Lean imports, so compiling the test modules alone cannot validate external data.

The [committed replay](committed-boot.md#run-the-example) also runs only on a release
dispatch. Its driver executes the weighted byte mutation and both full-disclosure paths.
Ordinary code changes typecheck the examples and audit their proofs. The replay runs
the full compiler and nine interactive trials per branch, which is expensive for an
edit to a single proof.

The compiled `boundary` suite checks the full mixed and empty payloads, a partition with
empty shards, stream-block messages, hint peaks and physical spatial openings. Building `SP1CleanTest` alone
only typechecks these fixtures. Build `sp1Checks` and run
`python3 scripts/run_bounded.py run python3 scripts/check_native.py boundary` to execute them.
CI selects the suite for changes in the fixture imports on either revision.

## Change a circuit or proof

Read the pinned Clean proving and performance guides first. Start with an existing feature's
semantic contract, bundled circuit and soundness/completeness proofs. Add a positive or adversarial
executable fixture when it exercises a meaningful semantic or process boundary; theorem proofs
already check ordinary implementation details.

Use narrow imports. Register a new module in the full root and, when core, the core root.
Keep To* additions independent of SP1 and write their upstream gap in the module docstring.
Complete consumer migrations without compatibility wrappers.

`lake env lean` does not rebuild dependencies and may exit zero on a stack overflow.
Use built dependencies and finish a Lean phase with the strict full build. Do not silence
kernel checking or add elaboration-budget escapes. Before performance changes, read
[proof patterns](agents/proof-patterns.md) and [profiling](agents/build-profiling.md);
measure the affected downstream consumer, not just the edited file.

## Validate the relevant boundaries

| Change | Additional check |
|---|---|
| Documentation/tooling | `python3 scripts/check_current_docs.py`; `python3 -m unittest discover -s scripts/tests` |
| Source organization | Root-index and layering guards; strict full build and lint |
| Retiring code | `python3 scripts/proof_closure.py --no-build` follows the audited capstone proofs through test roots and lists production modules outside their closure (use `--view headline` for the [main results](assurance.md#following-a-proof)); it is a report, not a gate |
| Public semantic targets | Compiled capstone contract review; explicit reviewed manifest update only for intended changes |
| Pins, ToClean, witness/export APIs | Fresh witgen/ensemble generation, Rust differential and relevant backend checks |
| Generated Sail | Regeneration identity, paired runtime compatibility, strict full build and trust scans |
| Trust tooling | Both compiled-library scopes and `lake env python3 scripts/test_trust_integration.py` |

The [assurance guide](assurance.md) explains what these checks do and do not establish.
Build artifacts and timings belong under .lake or in CI/PR evidence, not as maintained source reports.

## Dependencies and generators

Lean dependency values have one owner: lakefile.toml and its resolved manifest; the toolchain has
its own file. External SP1/Sail revisions and generated fingerprints live in
[provenance.json](../scripts/provenance.json). Run `scripts/check_pins.py` after changing them.
Documentation links to these sources rather than copying their hashes.

Update one Lake requirement at a time. Never run bare lake update, commit path dependencies or
use moving branch pins. A pinned commit must be reachable from a published branch/tag.
[Dependency notes](agents/lean-sail-notes.md) explain the Sail runtime/generator pairing.
Regenerate through the owned scripts; do not hand-edit generated Lean.

Keep disposable outputs under `.lake`; Rust targets, Node dependencies and compiler caches
are ignored throughout the tree. Sail sources live under `.lake/generated/sail`; generated Rust
AIR and witness fixtures are also regenerated outside Git. Keep independent reviewed source
inventories and handwritten conformance cases versioned.
Do not ignore lockfiles, provenance or reviewed contract snapshots.

After every build has stopped, `python3 scripts/ci/trim_lean_cache.py` reports
the disk space occupied by Lean's per-module setup files. Add `--apply` to
remove those inputs from the root and its local dependency builds. Lake
writes them again before elaboration. CI omits them from successful build
archives. Compiled modules, native objects, hashes and traces stay in place.

Before starting another heavy build, check for existing build workers. Never switch branches
while a build is reading that checkout. Preserve the measured concurrency settings and never kill
the Lean language server to stop a build.

## Documentation and review

Describe the final behavior and why it matters, with the checks actually run. Link current work
to its [tracking issue](roadmap.md). Durable policy belongs in the guides or source docstrings;
temporary restrictions name their owner and exit. Historical audits are dated records.
[AGENTS.md](../AGENTS.md) is the concise agent brief, not another architecture report.
