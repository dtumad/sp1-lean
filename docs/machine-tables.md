# From a machine trace to committed tables

The counter gives a small test of the interfaces used by the SP1 shard. Its states
are natural numbers, its field is `ZMod 97`, and it has a single increment event.
The public input fixes the initial and final values. The table verifier additionally
fixes the number of rows.

From the repository root, the following builds the proofs and their regression cases
in the standalone Lake package. It uses Lean dependencies only. It does not import
SP1, Sail, the Circom adapter or the Rust comparison suite.

```sh
cd backends/arklib
lake build --wfail CleanArkLibTest.Counter
```

For the deterministic statement alone, build `CleanArkLib.Counter`. On a shared
machine, run the [bounded wrapper](contributing.md#choose-a-validation-run) from the root.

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
length. It mentions no circuit rows or compiler outcomes.

[TableSystem](../backends/arklib/CleanArkLib/Table.lean) uses polynomial row and fixed-cell
equations, finite lookup membership, physical shape checks and exact signed channel
balance. The witness is the list of row arrays. In the [machine adapter](../backends/arklib/CleanArkLib/Machine.lean)
three distinctions matter.

* `compiled_satisfies` preserves the compiler's actual arrays, with their original order.
* `exists_satisfies_iff_statement` fixes the height vector in both directions.
* `language_iff` quantifies over heights. A general machine can have padding or several
  tables per event. [Counter.language_iff](../backends/arklib/CleanArkLib/Counter.lean)
  proves the stronger equivalence at a public height of exactly one row per event.

[BootTables.shard_iff](../backends/arklib/BootTables.lean) uses the same theorem for the
installed SP1 shard. It recovers a canonical header and a release execution. The fixed
context includes the two complete endpoints. In the ELF boot relation some provider
wiring still depends on private data. Applying the public verifier theorem below to the
whole boot claim would require resolving that dependence.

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
