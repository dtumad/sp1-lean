# From a machine trace to committed tables

A counter and a two-cell memory illustrate how a PolyFun trace becomes a Clean table
witness and an ArkLib constraint system. Both examples run independently of SP1.
The [ELF walkthrough](#from-a-file-to-two-witnesses) shows which steps carry over to the full shard.

The counter’s states
are natural numbers, its field is `ZMod 97`, and it has a single increment event.
The public input fixes the initial and final values. The table verifier additionally
fixes the number of rows.

From the repository root, the following builds the proofs and their regression cases
in the standalone Lake package. It uses Lean dependencies only. It does not import
SP1, Sail, the Circom adapter or the Rust comparison suite.

```sh
# On a cold checkout, fetch the Mathlib cache for the standalone package once.
(cd backends/arklib && lake exe cache get)
(cd backends/arklib && lake --no-cache build --wfail --iofail CleanArkLibTest.Counter CleanArkLibTest.Memory)
```

On a shared machine, run the [bounded wrapper](contributing.md#choose-a-validation-run)
from the root. To use the counter in a Lean module, import `CleanArkLib.Counter` for
the deterministic statement or `CleanArkLib.CommittedCounter` for the opening game.
Both expose the Clean example as `Clean.Air.Flat.CounterExample`. For trace cuts, import
`ToClean.PolyFun.Trace` directly. The counter and memory proofs use that module
internally.

## Clean and the compiler

Start at [CounterExample.trace_of_statement](../ToClean/Examples/Counter.lean). Each transition
row satisfies a field equation and a static lookup in 0 through 14. The lookup rules out
the apparent increment from 96 to 0. Two public assertions bound the endpoints by 15,
including when the physical table is empty.

The State channel authenticates the unordered edge multiset. Balance alone admits a
[disconnected cycle](../ToClean/Examples/StateBalance.lean). Here the source bound makes
the natural state strictly increase on each edge. The [ranked walk theorem](../SP1ToMathlib/RankedGrounding.lean)
then recovers a path that uses every occurrence exactly once. Physical order may differ
from execution order.

For the counter, [`Channel.transitionLedger`](../ToClean/Air/UnitBalance.lean)
lists one pull and one push per step. SP1 starts with the actual Clean interactions.
A [typed view](../ToClean/Air/TypedInteractions.lean) recovers each message while
retaining its direction and count. Erasing the view preserves repeated occurrences
and padding in order. [`PairProjection`](../ToClean/Air/PairedInteractions.lean)
pairs the active pulls and pushes, even when a single
[Memory row](../SP1Clean/Soundness/SystemMemoryRows.lean) contributes several pairs.

Both proofs use `Channel.balanced_iff_of_activeMessages`. With counts in {0, 1},
balance means the two lists of active messages agree up to permutation. The State
boundary contributes a final pull and an initial push. Cancelling that pair gives
the endpoint equation used by the walk proof. A lookup with larger multiplicities
still needs the weighted balance equation.

[EnsembleCompiler](../ToClean/Air/CompleteEnsemble.lean) takes data. Its soundness field
checks both the supplied execution and the witness it returned. Completeness requires
success on every semantic execution in the stated domain. A compiler implementation
may use a scheduler, provided it proves these properties. The counter constructs rows
directly. This leaves the correctness of Clean's general witness scheduler a separate
question.

## PolyFun and ArkLib

[Realizes](../ToClean/Air/Realizes.lean) relates a Clean ensemble to a PolyFun labeled
machine. Its interpretation consists of a trace between the public boundary states and
a predicate on the header and events. The counter's predicate bounds endpoints and
length. It mentions no circuit rows or compiler outcomes. `Realizes.statement_iff`
characterizes raw acceptance. `Realizes.toCompleteEnsemble` keeps both logical
directions when a client only needs the public specification.

[TableSystem](../backends/arklib/CleanArkLib/Table.lean) uses polynomial row and fixed-cell
equations, finite lookup membership, physical shape checks and exact signed channel
balance. The witness is the list of row arrays. The [machine adapter](../backends/arklib/CleanArkLib/Machine.lean)
exposes the following theorems in the `CleanArkLib.TableSystem` namespace.

* `compiled_satisfies` preserves the compiler's actual arrays, with their original order.
* `exists_satisfies_iff_statement` fixes the height vector in both directions.
* `language_iff` quantifies over heights. A general machine can have padding or several
  tables per event. [`CleanArkLib.Counter.language_iff`](../backends/arklib/CleanArkLib/Counter.lean)
  proves the stronger equivalence at a public height of exactly one row per event.

[`SP1Clean.Export.BootTables.shard_iff`](../backends/arklib/BootTables/Packed.lean)
applies `CleanArkLib.TableSystem.language_iff` to the installed SP1 shard.
It recovers a canonical header and a release execution. The fixed
context includes the two complete endpoints. The [ELF relation](../backends/arklib/BootTables/Public.lean)
removes both from setup. Its proof uses the decoded endpoints to show why every
accepting assignment represents a real execution.

## Two cells and a private sequence of accesses

Start the memory at `(1, 2)`. A write of 7 to the left cell, a read of 7 on the left
and a read of 2 on the right finish at `(7, 2)`. Reading the right cell first gives
the same public header. The verifier sees the endpoints and length. How can we
recover which sequence a particular witness describes?

1. In [the PolyFun machine](../ToClean/Examples/Memory.lean), a direction is an
   enabled read or write. A read has to return the current value. A write updates
   just the addressed cell.
2. Each Clean row contains the incoming clock, both cells and the three access
   fields. The State channel connects the incoming and outgoing states. The
   four-step bound keeps the clock strictly increasing in `ZMod 17`, so the
   balanced edges form one walk. Physical row order can differ from clock order.
3. [The ArkLib installation](../backends/arklib/CleanArkLib/Memory.lean) fixes
   four slots for every trace. Five header fields, four occupancy flags and
   four six-field rows use 33 field elements. Only the compiler receives the
   private sequence. `check_iff` relates the Boolean verifier to satisfaction
   for arbitrary cells. `trace_iff` proves both directions for **each sequence**
   recovered by `extract`, including traces with identical public headers.

The memory example uses `CleanArkLib.TableSystem.Slots.language_iff` with a fixed
capacity vector. Import `CleanArkLib.Memory` for the proofs. The
[executable cases](../backends/arklib/CleanArkLibTest/Memory.lean) also use `meta import CleanArkLib.Memory` to run `#guard` checks in module mode.
They construct both sequences and submit rows directly, bypassing compilation. Reordering
intact rows preserves the recovered trace. A stale read can satisfy its local
equation and still fail because its incoming memory disagrees with the preceding
write. A hole in the occupancy mask fails even when compaction would produce
a valid table.

## VCVio and the opening game

[CommittedTables](../backends/arklib/CleanArkLib/CommittedTables.lean) fixes the
ensemble, height vector and header before the prover commits. The prover sees all
challenges before it opens. The verifier checks **all** opened rows, including finite
lookups. For each channel and round it checks a [Clean prefix scan](../ToClean/Air/BalanceScan.lean)
on the same cells. Only the balance check uses randomness.

An invalid opening either fails a deterministic check or has a nonzero channel
polynomial. A single such channel suffices. Each round shares one fresh vector across
channels. The degree bound uses the maximum physical occurrence count minus one,
including repeated messages and zero multiplicities. For a fixed opening the error is
at most `(d / |F|)^rounds`.

For adaptive openings the [binding reduction](../backends/arklib/CleanArkLib/CommittedCheck.lean)
replays the continuation after the commitment. The bound adds the square root of the
binding advantage of that explicit adversary. Perfect correctness of the scheme
gives perfect completeness for honest openings.

The [committed counter](../backends/arklib/CleanArkLib/CommittedCounter.lean) has
`d = max (2 * n + 1) 3`, at most 31 for `n ≤ 15`. The [tests](../backends/arklib/CleanArkLibTest/Counter.lean)
specialize the bound to the impossible claim of going from 2 to 5 in two steps.
The per-round term is `5 / 97`. This field is for illustration. An actual security
estimate also needs a choice of commitment and an analysis of its binding advantage.

The experiment reveals the full rows. It establishes neither hiding nor succinctness,
and provides no Fiat–Shamir theorem. The exact table relation uses ArkLib's constraint
system API. Compiling it to a single R1CS matrix, proving equivalence with released SP1
Rust, verifying the released verifier and extending ISA coverage remain separate tasks.

## From a file to two witnesses

The [Lean example](../SP1CleanTest/Alignment/Core/BootElf.lean) builds a two-segment
supervisor ELF. Both paths read a private byte. One path skips an ADDI, the other
executes it. Both write byte 42 to the public output and halt with exit code zero.
The [public budget](../SP1CleanTest/Alignment/Core/BootExecution.lean) has 4,896
physical row slots across 130 tables. Both paths have eight shared register and RAM
edit slots, two positions per hint queue and one per diagnostic stream. With the [generated Sail dependencies](contributing.md) prepared, run
the example and build its ArkLib specification from the repository root.

```sh
python3 scripts/run_bounded.py build SP1CleanTest.Alignment.Core.BootPublic sp1Checks
python3 scripts/run_bounded.py --expect "0 failed" run .lake/build/bin/sp1Checks --case BootElf.branches
```

[BootPublic.lean](../SP1CleanTest/Alignment/Core/BootPublic.lean) connects this
file to the ArkLib interface. Its theorems live in `SP1CleanTest.Core.BootElf`.
`installation` opens the same public program for both branches.
`assignment_iff` is the proof to inspect if you change one of
the fields. It applies even when the executable checker rejects the assignment.

The case checks the public layout bounds, runs the executable checker for
both rows of this table, reopens the fields, and rejects mutations
to the physical header, occupancy mask, memory edits, hint marker and an unread
register. It also rejects a one-position queue for a one-byte hint because the
start marker needs its own position.

| Private suffix | Execution events | Padded ADDI rows | Changed registers and RAM words |
|---|---:|---:|---:|
| `[[0]]` | 17 | 8 | 2 |
| `[[1]]` | 18 | 16 | 5 |

### Which implication to inspect

1. [`ExecutionPath`](../SP1Clean/Semantics/Execution/ExecutionPath.lean) is a PolyFun trace.
   Each direction carries a valid ordinary instruction or syscall and its successor state.
   [`PFunctor.DynSystem.Labeled.Trace.split`](../ToClean/PolyFun/Trace.lean) cuts a trace at any event count,
   preserving the full intermediate state.
   [`ElfBootClaim.Executes`](../SP1Clean/FormalModel/ElfBootClaim.lean) fixes the
   file, hint suffix and observations. The program comes from loading the file.
2. Import `SP1Clean.Export` and open `SP1Clean.Export.NativeShard.SpatialReads.Payload`.
   [`realizes`](../SP1Clean/Export/NativeShardRealization.lean) gives the installed
   Clean assembly a checked compiler and the reverse implication from
   arbitrary accepting tables. `formalEnsemble` projects the resulting Clean
   specification. `checkExecution_sound` recovers the release execution on the
   exact submitted tape even for rows supplied independently of the compiler.
   The [boot compiler](../SP1Clean/Export/BootExecution.lean) obtains the labels
   by running the guest within its event budget.
3. [`compiled_slots_fit`](../SP1Clean/Export/BootSlotCapacity.lean) and
   [`compileEdits?_release_iff`](../SP1Clean/Export/BootEditWitness.lean)
   give sufficient public storage for every execution in the preset. These
   worst-case bounds can reach 2³⁰ rows in one table. The small example checks
   its own fit and never allocates those worst-case vectors.
4. [`Registers.matches`](../backends/arklib/BootTables/Registers.lean)
   replaces the final register provider’s fixed cells with 32 reads from the
   same memory edits. [`Ram.matches`](../backends/arklib/BootTables/Ram.lean)
   checks the signed endpoint differences of the final byte intervals against
   those edits. Combining both replacements preserves the signed counts in the
   original tables. [`Gates.exists_iff`](../backends/arklib/CleanArkLib/Gates.lean)
   connects a local Clean assertion to its polynomial equations with a private
   vector of auxiliaries. The [boot controls](../backends/arklib/BootTables/Controls.lean)
   apply this to the zero register and the canonical queue, control and stream
   encodings characterized by [`Advice.valid_iff`](../SP1Clean/Export/BootAdvice.lean).
   The [node and suffix checks](../backends/arklib/BootTables/HintNodes.lean)
   share those length columns. The [word check](../backends/arklib/BootTables/HintWords.lean)
   uses the same byte tape for the complete incoming queue, including unread
   hints and mandatory padding words. The [outgoing walk](../backends/arklib/BootTables/Snapshot.lean)
   checks the terminal queue in tape order. Each of these providers uses
   [the same public offsets](../backends/arklib/BootTables/Provider.lean).
   The [WRITE metadata check](../backends/arklib/BootTables/Streams.lean)
   reads the public reply list at the same cursor used by the endpoint.
   The [block check](../SP1Clean/Export/BootBlockCells.lean) compares the
   same streams with the physical payload cells in their original order.
   [The terminal checks](../backends/arklib/BootTables/Terminals.lean)
   use those masks, the header and the same RAM bytes. The theorem
   `Packed.withTerminals_iff` identifies the endpoint values that every
   accepting assignment must supply.
5. [`Slots.statement_of_satisfies`](../backends/arklib/CleanArkLib/Slots.lean) recovers
   a LogUp statement at the occupied heights from any accepting cells.
   `BootTables.physical_header_iff` uses shard soundness to force the physical
   header without a second calculation of its fields.
6. [The installation theorem](../backends/arklib/CleanArkLib/Installation.lean)
   compares two ensembles at the same physical positions. The
   [boot instantiation](../backends/arklib/BootTables/RowInstallation.lean)
   preserves all 70 channel names and arities. The three terminal rows share
   [polynomial parameters](../backends/arklib/BootTables/Parameters.lean) with
   the verifier. The edited memory pulls use the same opening as both
   memory providers.
7. Import [`BootTables.Public`](../backends/arklib/BootTables/Public.lean) from the root package
   for the ELF interface in `SP1Clean.Export.BootTables.Public`.
   `checkAssignment_iff` includes the preset and layout guards. `check_iff`
   applies after the loader and those public checks have succeeded. For a policy
   `layout`, `(extract layout).preserves` recovers the execution for the submitted
   suffix. `elf_executes_iff` gives both directions at the release
   layout, including loader failure. `release_iff` proves that the packed and
   public checks agree on **every** field vector under the preset, with
   both checks using the same `releaseLayout`.

### Limits of the SP1 result

The public inputs determine the policy, table layout and equations. The
verifier evaluates shared coefficients on the submitted header and advice
before binding the row variables. The [installation details](semantics.md#how-the-public-installation-is-checked)
explain the roles of the terminal counters, gates and ledger checks.
This is deterministic table satisfiability. It uses exact weighted balances,
natural occurrence guards and internal field witnesses. The example uses
the proved decision procedure. It does not construct a single sparse matrix
or run a cryptographic prover. The [committed ELF experiment](committed-boot.md)
binds this assignment before the challenges, including the sources of all
provider traffic. It also explains the additional cost of a dense interactive
check of the byte ledger.

The native proof covers 25 ordinary instruction families and eight inline calls.
It includes the released 48-bit bound on enabled jump links. The Keccak proofs
cover a separate accelerator. The [SDK policy check](../SP1Clean/Export/ElfMachineKey.lean)
has a conditional soundness theorem. Proving that the constructor always meets
that policy, integrating Keccak into boot and proving the released cryptographic
verifier sound remain open. For constructed Core records, [fresh hint addresses](../SP1Clean/Export/ShardMemoryFreshness.lean)
suffice to pair memory messages across arbitrary cuts. The
[loaded-word counterexample](../SP1CleanTest/Alignment/Core/BootElf.lean) shows
why unrestricted native execution does not imply even this part of Core acceptance.
