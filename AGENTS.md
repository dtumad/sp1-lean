# Working on sp1-clean-native

This library specifies and proves native Clean circuits for SP1's RISC-V execution model.
Lean owns the circuit definitions and semantic proofs. The intended integration is Clean's
built-in Lean → Rust AIR/witness export, compared with a pinned SP1 release in Rust.
Reverse extraction and its faithfulness-only layer are retired. Keep comparisons against
independent released Rust sources; do not add another extraction IR or interpreter.

## Current work and scope

Preserve the native execution contract while moving verifier setup to public inputs.
Migrate all in-repository consumers and delete superseded implementations. Keep distinct
results and checked counterexamples.

- [Architecture campaign #16](https://github.com/dtumad/sp1-lean/issues/16) owns module boundaries
  and model consolidation; [#33](https://github.com/dtumad/sp1-lean/issues/33) owns module mode.
- Preserve the complete Sail, host and clock contract of the [native capstone](docs/semantics.md).
  Released Core chain and SDK correspondence are tracked in #29.
- [Export #28](https://github.com/dtumad/sp1-lean/issues/28) and
  [Rust comparison #29](https://github.com/dtumad/sp1-lean/issues/29) own integration.
- [#6](https://github.com/dtumad/sp1-lean/issues/6) owns the generated Sail workaround;
  [#41](https://github.com/dtumad/sp1-lean/issues/41) owns measured build hotspots.

Keep progress in those issues and PRs. Documentation describes durable contracts, current
limitations and temporary choices with exit conditions; it is not a development log.

## Architecture and upstream policy

Organize towards Semantics / Circuits / Machine / Export, with pure contracts below circuit
implementations and feature-local proofs. Follow Clean's Specs / Types / Gadgets / Air / Backends
separation where it applies. See [architecture](docs/architecture.md) for the current layout.

`ToClean` and `SP1ToMathlib` mean **To Upstream**. Keep additive APIs there, in upstream
namespaces, with a module docstring describing the missing upstream capability. They may not
import SP1Clean: SP1ToMathlib imports Mathlib; ToClean imports Clean and may use SP1ToMathlib and PolyFun. Delete the local addition and repoint imports when upstream supplies it.
The project-qualified `SP1ToMathlib` module root keeps these imports distinct from VCVio’s
`ToMathlib` library when building the ArkLib backend.
A fork is justified only for a necessary change to an existing upstream declaration that an
extension cannot express. Keep the patch minimal and document its upstream exit.

Reuse Clean's extraction IR, lowering, Rust emitter and witness machinery. Do not introduce a
parallel emitter, expression format, interpreter or scheduler. Upstream witness generation does
not by itself prove completeness or final-data agreement.

Use one complete execution transition and PolyFun trace vocabulary. Finite snapshots and their
realized Sail states are different useful representations; Memory and host boundaries are
projections. Reuse the canonical Clean ledger and typed physical inventory. Derived views must
preserve repeated keys, zero-multiplicity occurrences and count bounds.

## Proof and assurance discipline

- All released proofs must be kernel checked: no sorry, project axioms, proof deferrals or
  kernel-check bypass. Do not raise elaboration budgets to hide structural problems.
- Production code never uses native_decide. Executable checks using it belong only in
  SP1CleanTest. The compiled trust audit rejects native certificates in production,
  including those produced by bv_decide. The [trust policy](docs/assurance.md) names
  the generated Sail externs. Never widen these exceptions as a cleanup shortcut.
- Specs state semantic meaning, not copies of constraints. Compose bundled Clean subcircuits
  through their circuit interfaces. A reusable proof boundary is a FormalCircuit,
  GeneralFormalCircuit or FormalAssertion; an unbundled Circuit is not a substitute.
- Start soundness/completeness proofs with circuit_proof_start. Pass explicit elaborated
  metadata into factored bundles. Prefer upstream default obligation tactics, supplying missing
  circuit_norm lemmas rather than duplicating plumbing.
- Preserve the full capstone domain: arbitrary bounded local segments, complete authenticated
  boundaries and all eight host calls. Do not add caller-supplied readiness, grounding, provider
  validity, syscall inactivity or conservative compiler footprints to close a target.
- When a completeness claim fails, keep a checked example and identify the responsible
  layer. Fix avoidable representation costs and prove the replacement preserves the semantic
  contract. Justify release restrictions against released SP1 and derive shard presets from
  the installed table heights and complete channel ledgers. Keep the wider Sail model available.
- Native semantic correctness, agreement with SP1, correctness of code generation and
  cryptographic verifier soundness are distinct claims. Rust comparisons are tests, not a
  formal lowering proof. Do not claim deterministic verifyCore acceptance implies execution
  without the cryptographic assumptions and error bound.

Read the pinned Clean documentation before nontrivial proof work:
`.lake/packages/Clean/AGENTS.md`, `doc/proving-guide.md`, `doc/performance-problems.md`,
`doc/witgen-authoring.md` and `Clean/Air/README.md`. Local
[proof notes](docs/agents/proof-patterns.md) cover SP1-specific pitfalls.

## Build and validation

```sh
python3 scripts/prepare_sail.py
lake env git -C .lake/packages/VCVio submodule update --init --depth 1
python3 scripts/run_bounded.py build SP1Core ToClean SP1ToMathlib SP1CoreTest SP1Clean BootTables BootR1CS CleanArkLib.CommittedCounter CleanArkLib.CommittedSlots CleanArkLib.CommittedMemory CleanArkLib.NeutralBalance SP1CleanTest sp1Checks bootFixtures
python3 scripts/run_bounded.py run lake lint -- --no-build
python3 scripts/run_bounded.py run scripts/run_audit.sh
python3 scripts/run_bounded.py run python3 scripts/check_examples.py --no-build
python3 scripts/run_bounded.py run python3 scripts/check_native.py
```

The defaults `lake build` and `lake test` need only the pinned Lean dependencies. Run
`python3 scripts/check_lean_default.py --write` after import changes to refresh the independent
indices. Keep external fixture readers under `SP1CleanTest/Integration`. SP1Core and the full
SP1Clean proof tree also require the fingerprinted Sail model. New modules
must be indexed by SP1Clean.lean and, if core, SP1Clean/Core.lean. Root coverage and import
boundaries are checked by python3 scripts/check_modules.py.
Use the same package options locally and in CI. Passing means no errors, warnings or stray info
messages. Do not add linter debt; documented site-specific exceptions must have a concrete reason.
The existing scripts/nolints.json and package opt-outs are a burn-down list, not a precedent.

`lake env lean` does not rebuild dependencies and can exit zero on a stack overflow. Build the
changed dependency closure first and finish a Lean phase with the strict full build. Process
runners must check complete expected output as well as exit status. Inspect both main and test
compiled trust scopes; public/private visibility must not hide transitive dependencies.

Use `python3 scripts/run_bounded.py --lib LIB scratch .lake/dev/probe.lean` for isolated probes.
The guard samples process-group usage and serializes cooperating worktrees. It cannot see
unrelated jobs. Check running builds before starting another. See the
[validation policy](docs/contributing.md#choose-a-validation-run) for thresholds and CI gates. Never switch branches or overwrite sources read by
an active build. Avoid concurrent heavy builds; LEAN_NUM_THREADS controls Lake's pool (there is no
Lake -j option). Preserve the measured child-lean settings in lakefile.toml. Never kill lean --server
or lake serve; stale lean --worker processes are distinct from build workers.

Performance changes need measurements of affected consumers, not just the edited proof.
Keep expensive values opaque, hypothesis types folded and shared expressions shared. Dropping
`by exact` can remove useful proof opacity. Do not repeat failed performance experiments without
new evidence. Keep timing transcripts with PR artifacts.

## Pins and generated files

Lean dependencies are owned by lean-toolchain, lakefile.toml and lake-manifest.json.
External SP1/Sail generator revisions and output fingerprints are owned by
[scripts/provenance.json](scripts/provenance.json). `scripts/check_pins.py` checks them against
actual inputs/outputs; hashes are not copied into this guide.

No path dependencies or moving branch pins. Update one Lake requirement at a time; never run bare
lake update. Read [dependency notes](docs/agents/lean-sail-notes.md) before a pin change. A revision
must be reachable from a published branch/tag so a fresh clone works.

LeanRV64D and the Sail runtime move as a compatible pair. Prepare the fingerprinted model under
`.lake/generated/sail` with `scripts/prepare_sail.py`; its cache miss uses the pinned generator.
Regenerate through scripts/sail-config/generate_lean_rv64d.sh; never hand-edit it or commit its
output. The separate RvfiDii Lake library
is a temporary elaboration workaround owned by #6. SP1 comparisons use the released Rust
revision in provenance; generated Lean-to-Rust artifacts belong under the ignored build tree.

For pin/ToClean/export changes, run fresh ensemble AIR/witness regeneration and the
applicable Rust/backend comparisons, in addition to the full Lean checks. Preserve independent
source-side comparison: a generated inventory cannot authenticate itself.
