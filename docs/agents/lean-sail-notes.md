# Lean and Sail dependencies

The authoritative Lean graph is lakefile.toml, lake-manifest.json and lean-toolchain.
External generator inputs are in [provenance.json](../../scripts/provenance.json).
No path dependencies or moving branches; update one Lake requirement at a time.

Keep every dependency shared with Clean at the revision in the pinned Clean manifest.
CompPoly remains inherited from Clean; upgrade it through Clean rather than adding a root
override. Independent PolyFun or Sail updates must preserve this shared dependency graph.

The root and [standalone ArkLib package](../../backends/arklib/lakefile.toml)
both import Clean, ArkLib and PolyFun directly. Update their requirements together.
Run `python3 scripts/check_pins.py --source-only` to compare the toolchains, direct
requirements and every shared repository and commit before fetching dependencies.

A commit must be reachable from a published branch/tag: a warm local git object can hide a pin
that a fresh Lake clone cannot fetch. Validate a changed pin in a clean checkout.

The generated LeanRV64D model and Sail runtime are a compatible pair. Updating one can invalidate
generated namespaces, memory result types and every symbolically reduced proof. Regenerate through
[the owned pipeline](sail-model-provenance.md), never by editing generated Lean.

## Shared proof interfaces

This toolchain uses [upstream ArkLib](https://github.com/Verified-zkEVM/ArkLib/commit/5ef00c63169a9e5a51afcc72930b8eefc8a1a5cc)
directly. The [access handler](../../backends/arklib/CleanArkLib/ToArkLib/ExtractorAccess.lean)
and [uniformity contract](../../backends/arklib/CleanArkLib/ToArkLib/UniformKnowledgeSoundness.lean)
come from the [ArkLib proposal](https://github.com/dtumad/ArkLib/commit/b155d90fd74a01fbaef02cdfb491cb35b3469a10).
This Lean 4.36 adapter keeps only the plain game and the operations needed
by the field reader. It constructs `MeasuredProgram` directly on the older
PolyFun pin. FRI also uses the oracle game and local arithmetic on Lean 4.37.
Delete the two extension files and switch the extraction client to upstream
imports when ArkLib exposes the fixed-program contract. Keep the checked
specialization to the upstream measured game.

The [byte reader](../../ToClean/Gadgets/ByteChunkReads.lean) uses the path
API available on this pin. When the dependency graph includes the
[PolyFun sensitivity lemmas](https://github.com/dtumad/PolyFun/tree/92b4181cd8316aa20f6a12ae337e479eff75d153/PolyFun/PFunctor/Free/Path),
use `Path.mem_positions_of_output_ne` for one required address and
`Path.sum_le_charge_of_sensitive` for a finite set. The queue-specific
proofs still supply the changes of input that affect just one answer.

[ReadCodes](../../ToClean/Gadgets/ReadCodes.lean) carries the
[PolyFun reply-code lemmas](https://github.com/dtumad/PolyFun/commit/9c7b807821c21294b3bb74219363034d3e262a84)
for this Lean 4.36 pin. The two-slot proof uses the binary bound on
the sum of the path charges. The single-chunk proof uses the bound
on the number of distinct outputs at a given budget. Remove the local
module and import `PolyFun.PFunctor.Free.Path.Kraft` when available.

The [Clean compatibility branch](https://github.com/dtumad/clean/commit/e9f4cc77da1cdddc920af2f5061ef8273f88c158)
ports existing circuit operations, arithmetic and Halo2 proofs to Lean 4.36
and the shared CompPoly revision. These changes affect upstream declarations.
Return both packages and the Rust lock to upstream Clean once its toolchain
and polynomial dependency agree with ArkLib. Regenerate the backend artifacts
and rerun the checked comparisons as part of that change.

## Clean update boundary

Keep both Lake packages, the Rust backend lock and the generated gadget manifest on
the same Clean revision. The [matrix adapter](../../backends/arklib/CleanArkLib/Flatten.lean)
uses Clean's O0 `compileConstraintsFromPlan_sound` to recover the source
constraints from an accepted assignment. In the other direction,
[the signal layout](../../ToClean/Backends/Circom/ProductLayout.lean) proves
that each generated wire depends only on earlier signals. The
[finite extension](../../ToClean/Backends/Circom/ProductWitness.lean) processes
the raw rows before deduplication and agrees with Clean's satisfying witness
on all allocated coordinates. Recheck the private suffix, local witnesses,
absorbed affine terms and exact signal count whenever the lowering changes.
The [table relation](../../backends/arklib/CleanArkLib/Table.lean) is independent
of this arithmetic compiler.

The [machine example](../machine-tables.md) is a narrow compatibility check for flat
ensembles, the compiler and the table verifier. For the
[Clean namespace change](https://github.com/Verified-zkEVM/clean/tree/3859ca0010487f06c433e97fc78ca1b55e47c622),
keep `Verifier` at the root. Qualify circuit operations as `Clean.Operations`, the
constant constructor as `Clean.const`, witness contexts as `Clean.Ctx` and the affected
evaluation lemmas under `ProvableType.Clean`. The counter has no dependency on RISC-V
sources. Treat a successful counter build as evidence about this interface only.

The [fixed-height proposal](https://github.com/Verified-zkEVM/clean/pull/542)
adds a special case to demand generation. A demand table can have a fixed
physical height even when none of its rows are active. In that case
[`FixedCellConstraints.columns`](../../ToClean/Air/FixedCellConstraints.lean)
must return that height and an empty list of column equations at each
position. The public slot equations, executable checker and ArkLib
installation all use this projection. Use the upstream
`EnsembleWitness.ofTables` when it becomes available and delete
[the temporary constructor](../../ToClean/Air/EnsembleBuild.lean).
Check the statement at the physical heights, including interaction
limits, before using the proposal's equivalence with active prefixes.

The [CompStark bridge at 0beabbb1](https://github.com/Verified-zkEVM/clean/blob/0beabbb1671e9c1dda4884b07c666a87ab93736f/backends/compstark/CleanCompStark/Batch.lean#L40)
requires an empty verifier. The [two-cell test](../../backends/arklib/CleanArkLibTest/Memory.lean)
proves this premise impossible for the example. An adapter must retain the
two state interactions or move them into authenticated rows tied to the
same public header. Neither proposal is required by the release pins.

Clean's [generator correctness proposal](https://github.com/Verified-zkEVM/clean/pull/480)
uses prover assumptions to establish generation. To use that result in a semantic compiler,
derive those assumptions from admissible traces and prove agreement with the requested events.
The counter and SP1 currently construct their witnesses directly.

A Clean-only pin change with the same Lean toolchain has no reason to change the
ISA sources. Verify the existing Sail fingerprint and keep the runtime and generator
paired until the Lean version or the generated interface needs to change.

## Temporary choices

| Choice | Reason | Exit |
|---|---|---|
| Module-mode Sail pair | Runtime #13 and generator #1742 supply module support; supplementary namespace openings follow the generated declarations | Consume compatible upstream revisions after those changes merge |
| Chunked Sail variants | Lean 4.35 and 4.36 both reject a flat variant with 245 payload constructors | A pinned Lean/compiler pair that accepts the flat layout, with full model and pattern-match validation |
| LeanRV64DRvfi library / legacy do | The discarded-action regression from Lean #15682 still exhausts its heartbeat budget on 4.36.0 | #6: pinned Lean/backend fix, regenerated/validated model and measured build |
| Per-architecture CMake config override | The current pipeline uses sail-riscv #1861 to keep the LeanRV64D identity. Direct Sail invocation with the same flags and explicit config reproduces all four stock/SP1 and legacy/module controls. | Switch when the generation pipeline can obtain the model’s backend flags reproducibly and still pass the four controls. |
| Disabled Sdtrig retirement | Upstream checks an internal trigger-write marker even when the extension is absent; the model patch preserves arbitrary unrelated registers | Consume an upstream revision that makes disabled trigger retirement independent of trigger bookkeeping |
| Current toolchain | The pinned Clean/PolyFun/Sail graph must be validated together | Deliberate coordinated compatibility review; never bare lake update |

## Useful proof details

Sail.ArchSem owns the effect monad and sequential interpreter. `SP1Clean.runSail` specializes
that interpreter to the generated architecture. State effects are compared after interpretation;
reordering writes is not an equality of the free-monad action syntax. Prefer generated LeanRV64D
shims and upstream composition laws when reducing executions.
Narrow imports keep generic arithmetic independent of the full Sail/Mathlib closure.

Sail's global integer tokens can capture adjacent identifiers beginning with i: write a space
after arithmetic operators. Lean module mode does not justify changing arithmetic meaning to
avoid a parsing issue.

Memory proofs require explicit configured-state hypotheses, including disabled pointer masking,
MPRV and PMP entries. These are semantic assumptions, not axioms to add to the trust policy.
The generated device configuration and its rationale are documented with the pipeline.

After a dependency change, finish with the strict full library/test build and compiled trust
checks. A standalone lake env lean invocation does not refresh dependent oleans.
