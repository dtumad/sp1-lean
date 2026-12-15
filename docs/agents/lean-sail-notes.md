# Lean and Sail dependencies

The authoritative Lean graph is lakefile.toml, lake-manifest.json and lean-toolchain.
External generator inputs are in [provenance.json](../../scripts/provenance.json).
No path dependencies or moving branches; update one Lake requirement at a time.

Keep every dependency shared with Clean at the revision in the pinned Clean manifest.
CompPoly remains inherited from Clean; upgrade it through Clean rather than adding a root
override. Independent PolyFun or Sail updates must preserve this shared dependency graph.

A commit must be reachable from a published branch/tag: a warm local git object can hide a pin
that a fresh Lake clone cannot fetch. Validate a changed pin in a clean checkout.

The generated LeanRV64D model and Sail runtime are a compatible pair. Updating one can invalidate
generated namespaces, memory result types and every symbolically reduced proof. Regenerate through
[the owned pipeline](sail-model-provenance.md), never by editing generated Lean.

## Clean update boundary

Keep both Lake packages, the Rust backend lock and the generated gadget manifest on
the same Clean revision. The current matrix adapter proves an ordered extension of
the original signals through `flattenExpr` and `VarMap.init`. When advancing to the
namespace and Circom changes, adapt [product layout](../../ToClean/Backends/Circom/ProductLayout.lean)
and [the lowering proof](../../backends/arklib/CleanArkLib/Flatten.lean) to the upstream
assertion lowering and signal allocation. Recheck both witness directions, including
the public prefix and the exact signal count. The [table relation](../../backends/arklib/CleanArkLib/Table.lean)
does not depend on Circom.

The newer lowering maps a variable to a checked signal index. Its
`compileConstraintsFromPlan_sound` theorem recovers flat constraint satisfaction
from an accepted matrix. For the converse, transfer the entire upstream witness
to the finite ArkLib signal vector, prove all references fit `nVars`, and check
agreement with the generated witness on the original coordinates. An existential
assignment of type `Nat → F` alone does not establish the finite-vector result.

The [machine example](../machine-tables.md) is a narrow compatibility check for flat
ensembles, the compiler and the table verifier. For the
[Clean namespace change](https://github.com/Verified-zkEVM/clean/tree/5555f218821b9c0555d63a8710a03141282a87de),
keep `Verifier` at the root. Qualify circuit operations as `Clean.Operations`, the
constant constructor as `Clean.const`, witness contexts as `Clean.Ctx` and the affected
evaluation lemmas under `ProvableType.Clean`. The counter has no dependency on RISC-V
sources. Treat a successful counter build as evidence about this interface only.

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
| Non-module SP1 consumers | Handwritten visibility migration follows the prepared module-mode Sail pair | #33: complete consumer migration and public/private trust checks |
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
