# Lean and Sail dependencies

The authoritative Lean graph is lakefile.toml, lake-manifest.json and lean-toolchain.
External generator inputs are in [provenance.json](../../scripts/provenance.json).
Use immutable Git revisions or release tags. Update one Lake requirement at a time.

The root and [standalone ArkLib package](../../backends/arklib/lakefile.toml)
directly require Clean, ArkLib and PolyFun on Lean 4.37. The root also pins
Mathlib and the Sail runtime. The standalone package inherits Mathlib. Both
packages inherit VCVio through ArkLib. Clean and ArkLib agree on CompPoly, so
neither SP1 package needs an override. Clean pins CompPoly directly over
CompElliptic's older transitive requirement. Keep this choice in Clean and
update shared requirements together.

Run `python3 scripts/check_pins.py --source-only` to compare the toolchains,
requirements and resolved repositories and commits without fetching anything.
After fetching, `python3 scripts/check_pins.py` also checks the shared graph
against Clean's and ArkLib's own manifests and verifies the Git revision and
tracked files of every resolved dependency. Use `--standalone` to check the
separate adapter checkouts without preparing Sail.

A commit must be reachable from a published branch or tag. A warm local Git object
can hide a pin that a fresh Lake clone cannot fetch. Validate a changed pin in a clean checkout.

The generated LeanRV64D model and Sail runtime are a compatible pair. Updating one can invalidate
generated namespaces, memory result types and every symbolically reduced proof. Regenerate through
[the owned pipeline](sail-model-provenance.md), never by editing generated Lean.

## Shared proof interfaces

[PolyFun](https://github.com/Verified-zkEVM/PolyFun/commit/82cc20d97ede5b8b38d4eaf36a9ce34614d511b1)
supplies the free programs, paths, `MeasuredProgram.ofFamily` and charge bounds.
The [byte reader](../../ToClean/Gadgets/ByteChunkReads.lean) describes which cells
a program can ask for. In the [extractor](../../backends/arklib/CleanArkLib/Extraction.lean),
[VCVio](https://github.com/Verified-zkEVM/VCVio/commit/f245a817ec6f5b1ad38ac024786bdaedcb8cdfac)
transports those path bounds to and from its worst-case cost predicate.
[ArkLib](https://github.com/Verified-zkEVM/ArkLib/commit/13a22165eb8e76a1b2e9e4b52ec814459071f1d8)
supplies the verifier, output decoder and measured knowledge game.

The following gaps have separate exit conditions.

* The [access handler](../../backends/arklib/CleanArkLib/ToArkLib/ExtractorAccess.lean)
  and [uniformity contract](../../backends/arklib/CleanArkLib/ToArkLib/UniformKnowledgeSoundness.lean)
  use the plain-input part of [ArkLib #1908](https://github.com/Verified-zkEVM/ArkLib/pull/1908).
  They fix one program before it sees the statement, transcript, decoded
  output or logs. Once available, import those upstream declarations and
  remove both files. Recheck the specialization to ArkLib's measured game.
* When [PolyFun #794](https://github.com/Verified-zkEVM/PolyFun/pull/794)
  is in the common graph, use `Path.mem_positions_of_output_ne` for one
  required address and `Path.sum_le_charge_of_sensitive` for a finite set.
  The queue proofs still supply the changes that affect just one answer.
* [ReadCodes](../../ToClean/Gadgets/ReadCodes.lean) carries the
  [reply-code lemmas](https://github.com/dtumad/PolyFun/commit/9c7b807821c21294b3bb74219363034d3e262a84).
  The two-slot proof uses the binary bound on the sum of path charges.
  The single-chunk proof uses the bound on distinct outputs at a given
  budget. Replace this file with `PolyFun.PFunctor.Free.Path.Kraft` when available.
* The [Clean port](https://github.com/Verified-zkEVM/clean/pull/546) changes
  upstream declarations for Lean 4.37 and the shared CompPoly revision.
  Return both packages and the Rust lock to upstream Clean once the pins
  agree. Regenerate the backend artifacts and rerun the comparisons.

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
| Module-mode Sail pair | The runtime, generated files and supplementary imports must use the module system together | Switch when upstream exposes the modules, range behavior, loop failures and interpreter laws required by the [generated model](sail-model-provenance.md) |
| Chunked Sail variants | Lean 4.35 and 4.36 both reject a flat variant with 245 payload constructors | A pinned Lean/compiler pair that accepts the flat layout, with full model and pattern-match validation |
| Per-architecture CMake config override | The generator uses the config override from the closed [sail-riscv #1861](https://github.com/riscv/sail-riscv/pull/1861) to keep the LeanRV64D identity. Direct Sail invocation with the same flags and explicit config reproduces all four stock/SP1 and legacy/module controls. | Switch when the generation pipeline can obtain the model’s backend flags reproducibly and still pass the four controls. |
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
