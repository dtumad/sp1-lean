# Assurance

Kernel-checked proofs, semantic review, generated-source provenance and independent executable
comparisons answer different questions. No one check substitutes for the others.

## Logical trust

The [trust policy](../scripts/trust_policy.json) permits Lean's three logical axioms
(`propext`, `Classical.choice` and `Quot.sound`) in each scope. The native SP1 library may
also depend on the listed external operations in the generated Sail interface. Those are
model inputs. Their presence in the interpreter does not mean that a supported execution
invokes them. The standalone ArkLib package gets only the logical baseline.

The compiled audit follows private proofs and dependencies. It rejects `sorryAx`, unknown
axioms and all compiler certificates in production, including those from `bv_decide`.
Only the test scope admits `native_decide` and `bv_decide` certificates. The scanner
normalizes generated counter suffixes. No part of the policy updates automatically.

```sh
python3 scripts/prepare_sail.py
python3 scripts/run_bounded.py build SP1Clean BootTables BootR1CS CleanArkLib.CommittedCounter CleanArkLib.CommittedSlots CleanArkLib.CommittedMemory CleanArkLib.NeutralBalance SP1CleanTest ToClean SP1ToMathlib
python3 scripts/run_bounded.py run scripts/run_audit.sh
python3 scripts/run_bounded.py run lake env python3 scripts/test_trust_integration.py
```

The scanner follows declaration types and bodies, including private declarations and mutual
families. Source-discovered module coverage and root-index checks prevent omission. Reports in
.lake/build/trust record source state, dependency graph, policy digest and classified dependencies.
Before importing its roots the pinned PolyFun scanner asks Lake whether their
dependency closure is up to date. Report mode can still emit counts from
an older build. We require `buildCurrent` to be the Boolean `true`, check
the expected module count and reject truncated or incomplete reports.
An isolated Lake fixture changes a source after compilation and checks
that the resulting report fails this gate. Source guards remain necessary
for anonymous examples and unused field defaults.

Both boot clients are main-scope audit roots. The [CI policy](contributing.md#choose-a-validation-run)
selects expensive executable comparisons by changed imports. Code changes always receive both
compiled trust scans and the semantic contract check. The [standalone adapter workflow](../.github/workflows/clean-arklib.yml)
also scans every module in `CleanArkLib` and `CleanArkLibTest`, including private
declarations. Its strict build covers nested files in both trees. The
fixture checker replays Lake diagnostics for that same module inventory
with `--no-build --wfail --iofail`. Only the three standard logical axioms
are permitted there. Native suites require a complete, ordered
list of named results against a reviewed inventory, including the final zero-failure summary.

## Following a proof

After a [full build](contributing.md#full-validation), inspect which local declarations a
theorem actually uses. The headline report starts with the four [README entry points](../README.md#which-theorem-should-i-read)
and the underlying native trace and machine. The second command isolates the two-game
equivalence and checks whether it uses the public ELF equivalence.

```sh
python3 scripts/run_bounded.py run python3 scripts/proof_closure.py --no-build --view headline \
  --name SP1Clean.Export.NativeShard.SpatialReads.Payload.exact_execution
python3 scripts/run_bounded.py run python3 scripts/proof_closure.py --no-build \
  --root SP1Clean.Export.BootTables.Practical.Setup.same_tapes \
  --name SP1Clean.Export.BootTables.Practical.Setup.reference_above_iff \
  --name SP1Clean.Export.BootTables.Public.elf_executes_iff
```

The traversal follows proof terms as well as statement types and stops at upstream
declarations. A module outside this closure can still support a different theorem, a
counterexample or a tactic. See [the short proof](../scripts/examples/BootRelease.lean) for
the extra reasoning that connects the two-game equivalence to a release witness.

## Semantic review

A theorem can be axiom-clean and state the wrong claim. Review the actual predicates and
quantifiers at these boundaries:

| Surface | Review question |
|---|---|
| [Shard.Executes](../SP1Clean/FormalModel/Shard.lean) | Complete source/target equality, real Sail/host execution, permissions and independently defined resource limits? |
| [Release statement](../SP1Clean/FormalModel/ShardRelease.lean) | Does each actual decoded JAL/JALR constrain `pc + 4 < 2^48` precisely when it writes a nonzero register, while preserving the broader Sail and commitment clauses? |
| [Jump-link row soundness](../SP1Clean/Proofs/Chips/JumpLinkBound.lean) | Does an arbitrary assignment satisfying the enabled physical addition and its high-limb constraint imply the same bound? |
| [Commitment statement](../SP1Clean/Semantics/Execution/CommitmentStatement.lean) | Every actual declaration agrees with one immutable digest; raw host overwrites remain operational and flags imply no coverage? |
| [Native Sail trace](../SP1Clean/Soundness/Shard/Trace.lean) | Raw committed acceptance yields the complete machine trace, with full RAM/register endpoints, clock and host obligations; no additional readiness premise? |
| [Seven-call subassembly](../SP1Clean/Export/InstalledAssembly.lean) | Does raw acceptance give one trace between the supplied complete states, with their commitments and the seven installed handlers? Do consecutive statements compose across equal realized boundaries? Does adding private generation inputs preserve acceptance for every header and height vector? |
| [Registered host calls](../SP1Clean/Soundness/HostRegisteredCalls.lean) | In the seven-call subassembly, do ENTER and VERIFY share one physical receiver, with one receipt per row and distinct instruction clocks? Does every instruction-produced call have an admitted full code and either an authenticated HINT_READ row or a successful host dispatch with the observed result? |
| [130-table native equivalence](../SP1Clean/Export/NativeShardRealization.lean) | Does acceptance at an arbitrary header and physical heights recover the release execution? Within the installed shard preset, does the data-only compiler generate rows accepted on the exact submitted tape? |
| [Committed ELF](committed-boot.md) | Are the provider ledgers and private endpoints fixed by the opening? Does the same tape execute? Which challenge, binding and output assumptions does each theorem require? |
| [ArkLib boot](../backends/arklib/BootTables/Public.lean) | Do accepted field assignments recover the same private suffix? Do the public checks agree with the decoded installation on every assignment, including malformed openings? |
| [Boot advice](../SP1Clean/Export/BootAdvice.lean) | Do empty and unread hints survive decoding? Are every queue length, output capacity and reply position justified by the original execution bounds? |
| [Shared RAM edits](../SP1Clean/Export/BootRamCells.lean) | What rules out a split zero run, a forged eligibility bit, missing padding and a changed row whose count is zero? |
| [Core memory handoff](../SP1Clean/Export/ShardMemoryFreshness.lean) | Where is first-use consistency required? What fails if a hint overwrites a loaded word? Which checks remain after message cancellation? |
| [Public capacity relation](../backends/arklib/CleanArkLib/Slots.lean) | Are the prefix flags, fixed cells and channel polynomials evaluated on the same fields? Does each occupied site count even at zero weight? |
| [Committed counter](../backends/arklib/CleanArkLib/CommittedCounter.lean) | Which challenge degree, loss and opening assumptions appear in the false-statement theorem? |
| [Keccak rows](../SP1Clean/Native/Chips/Keccak/PhysicalRounds.lean) | Does the permutation use exactly the physical round ledger? What still needs to connect the precompile to the supervisor assembly? |
| [Complete-boundary accounting](../SP1Clean/Export/BoundaryPayloadCuts.lean) | Does the signed change from the original RAM and host publishers equal the payload of the complete reached state at every cut, including an empty segment? |
| [Constructive shard chains](../SP1Clean/Export/BoundaryPayloadChainCompleteness.lean) | Are local witnesses independently generated at their own heights, joined at equal realized states, and tied to the exact concatenated labels through the final HALT? |
| [Shard composition](../SP1Clean/Export/ShardChain.lean) | Is each local statement checked at its own header and physical heights? Does the boot-to-HALT conclusion identify the last call on the same trace? |
| [Observation construction](../SP1Clean/Proofs/Completeness/ExecutionObservationEndpoint.lean) | Does semantic admissibility supply the padded consumer and all three terminal tables, with constraints, guarantees and signed ledgers tied to the 25 routed instruction families and the supplied endpoints? |
| [Shard targets](../SP1Clean/Soundness/Shard/Contract.lean) | Raw acceptance on the AIR side, total data-only construction on the semantic side, no hidden readiness premises? |
| [ADD contract](../SP1Clean/Semantics/Specs/Chips/Add.lean) and [register inputs](../SP1Clean/FormalModel/Contracts/RegisterInputs.lean) | Which facts does an accepted row imply? Which bounds must the witness builder supply? |
| [Reader contracts](../SP1Clean/FormalModel/Contracts/Readers.lean) | Live operand/address/clock observations, explicit assumptions and channel requirements? |
| [Complete execution](../SP1Clean/Semantics/Execution/Execution.lean) | One evolving complete Sail/host/clock state? |
| [Memory snapshots](../SP1Clean/Semantics/Memory/MemorySnapshot.lean) | Untouched locations, absent keys and full boundary changes covered? |
| [Rust coverage](../rust/sp1-comparison/inventory/coverage.json) | Released component agreement, native semantics and deliberately different public/host contracts distinguished? |
| [Fixed RAM capacity](../SP1Clean/Export/FixedRamCapacity.lean) | Does the installed provider impose a strict bound on changes between neighboring bytes at every public header and height? Does a bound on semantic boundary bytes leave room on both endpoint channels? |
| [Empty release execution](../SP1CleanTest/Alignment/Core/FixedRamCapacity.lean) | Does a uniform region compress to four RAM rows? Does a checked alternating region both admit an empty release trace and exclude every installed witness? |
| [Realizes](../ToClean/Air/Realizes.lean) | The intended public language rather than a vacuous profile? |

SP1 v6.10.0 gates the link addition on `is_real - op_a_0` and constrains the high result limb
to zero in both jump chips. The native chip proofs establish the resulting bound for every
satisfying row assignment. The installed-shard proof transfers this bound to every ordinary cut
of the accepted execution through the ordered physical CPU rows and the committed Program decode.
[Accepted execution proof](../SP1Clean/Soundness/HostFinalMemoryEncoding.lean) · [Released JAL AIR](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/machine/src/control_flow/jal/air.rs#L89-L96) · [Released JALR AIR](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/machine/src/control_flow/jalr/air.rs#L145-L152)

`python3 scripts/check_capstone_contract.py` builds the checked roots and compares their types
and semantic definition dependencies with the [reviewed manifest](snapshots/capstone-contract.json).
The [traversal](../scripts/capstoneContract.lean) follows local types, definition bodies
and constructors, including private dependencies. It uses the owning module to identify
local declarations. It rejects unsafe or partial declarations reached this way.
The separate axiom scan also follows theorem proofs.

The gate compares the entire serialized manifest, including row order. On a mismatch it
lists up to twelve changed declarations, starting with registered roots. Run
`python3 scripts/check_capstone_contract.py --show-all` to inspect every affected declaration.
Review the semantic changes before running `--update`. Even an explicit update requires a
complete record for each root and unique declaration names. Trust policy changes leave
this record untouched.

## Provenance and executable evidence

[Lake's manifest](../lake-manifest.json) resolves Lean dependencies.
[External provenance](../scripts/provenance.json) records SP1/Sail inputs and generated output
fingerprints. `scripts/check_pins.py` checks actual values, including repository URLs, generated
Sail/config hashes and every direct/transitive SP1 Cargo pin. Sail regeneration CI independently
compares fresh output with its recorded fingerprint.

Clean owns extraction, lowering, Rust printing and witness generation. Fresh exports are
regenerated twice; Rust compares actual released columns, AIR, interactions and executor effects.
The old extractor's faithfulness proofs are historical evidence, not current released-SP1 proofs.
Removing them does not turn the replacement tests into a formal code-generation theorem.

The retired faithfulness theorems quantified over all rows in their stated domains, relative to
the extracted Lean oracle; the reverse extractor's agreement with Rust was a separate trust
boundary. Current comparisons exercise the released Rust implementation and the forward export
path directly, principally through finite inputs and mutations. Native semantic proofs remain kernel checked;
library-wide universal equivalence with released SP1 AIR is not a current claim. Regressions that record known
differences are coverage of an open gap, not evidence that the gap has been closed.

ADD, ADDI, ADDW, SUB and SUBW additionally have an exact algebraic guard: upstream symbolic degree bounds and a complete
interpolation grid check row-constraint equivalence, with full affine interaction comparison.
The supervisor profile fixes the untrusted-program mode flag to zero; unexpected public-input
dependencies fail. It includes arbitrary inactive rows and only substitutes a zero column after both AIRs
independently enforce it. This decision procedure trusts the Rust checker, evaluators, degree
bounds and layout/channel adapters; it is not a Lean-kernel or code-generation proof.

Real-row non-vacuity, accepted and adversarial assemblies, released-SP1 Rust comparison and
independent WASM/R1CS witnesses supply distinct tests. The shared example runner rejects malformed
or incomplete JSON, mismatched expectations and Lean diagnostics even after a zero exit.
Repeated and zero-multiplicity occurrences, provider demand, padding and alternate valid witnesses
must survive fixture consolidation.

## Current and future claims

See [semantics](semantics.md) for the exact proved/open boundary. Native ROM/host strengthening
does not automatically agree with Rust. Lean → Rust export uses independent released-SP1
comparisons for declared profiles. These tests do not supply a formal lowering theorem.

Cryptographic knowledge soundness, transcript/PCS assumptions, extraction error bounds and
Core/Compressed/Plonk/Groth16 distinctions remain separate from AIR-to-execution correctness.
Dated reports under audits are historical evidence; use current builds and predicates for a new claim.
