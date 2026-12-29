# One committed opening for an ELF

A one-byte hint chooses whether this guest executes an ADDI. Both branches print
42 and halt with exit code zero. The public statement cannot tell them apart.
**If a prover opens an assignment for one branch, the execution claim must hold
for the tape read from that very assignment.** An invalid assignment is also a
failure, even when its tape happens to execute successfully.

This example follows the [bounded execution semantics](semantics.md) through
Clean's constraints, ArkLib's table relation and two randomized checks. Start
with [the counter and two-cell memory](machine-tables.md) for smaller examples
using the same interfaces.

## Run the example

Use the pinned toolchain and [prepare the model and dependencies](contributing.md).
From the repository root, run the following commands separately.

```sh
python3 scripts/run_bounded.py --gib 4 build BootTables SP1CleanTest.Alignment.Core.BootProtocol SP1CleanTest.Alignment.Core.ByteMutation
python3 scripts/run_bounded.py --gib 3 --expect "PASS committed boot" run lake env lean --run scripts/examples/BootProtocol.lean
```

The [driver](../scripts/examples/BootProtocol.lean) starts with a separate
[eight-call guest](../SP1CleanTest/Alignment/Core/ByteMutation.lean). It changes
one SP1Byte push for `(6, 0, 16, 0)` from 240 to 239. The ordered list of 3,255
keys and all 1,676 zero-weight positions stay fixed. The exact residual is
−1 and a fixed scan detects it. This isolates the signed balance check.

The [ELF replay](../SP1CleanTest/Alignment/Core/BootProtocol.lean) then installs
one public policy, compiles `[[0]]` and `[[1]]` and checks both verifiers.
It also tests an invalid start marker, a change to an unused RAM value,
a different opening of a disclosed assignment and a forged round polynomial.
A zero tuple challenge deliberately exercises a pole. The replay is a release
check and can take several minutes. Its fixed challenges make the test
reproducible. The probability theorems draw fresh challenges in protocol order.

## What the verifier knows

The ELF, public inputs, observations, commitments, limits and capacity policy
are fixed first. [`Practical.install?`](../backends/arklib/BootTables/Practical.lean)
loads the file and checks the preset, layout and range guards. It requires one
native byte channel of arity four, a cube large enough for it and upper bounds
on the two scan degrees. A failed check yields no verifier.

[One field vector](../backends/arklib/BootTables/Opening.lean) determines the
advice, a shared register and RAM edit vector and every table cell. In particular
it fixes the masks, source and target queues, terminal measurements and
coefficients derived from private endpoints. The verifier can reconstruct
provider data from this vector. There is no later choice of a private endpoint
or an uncommitted counter that can change the original ledgers.

There are two different capacity claims.

* [`Public.elf_executes_iff`](../backends/arklib/BootTables/Public.lean) and
  [`Committed.complete`](../backends/arklib/BootTables/Committed.lean) give the
  full release preset an assignment for every executing tape. The public
  per-family bounds are conservative and can be enormous.
* The smaller [example policy](../SP1CleanTest/Alignment/Core/BootPublic.lean)
  has 4,896 row slots across 130 tables. The theorem `Setup.compiled` applies
  when `Packed.compile?` succeeds. These two executions take 17 and 18 events
  and use two and five edits respectively. The smaller policy carries no
  guarantee that every execution in the release preset fits.

## Proof map

The SP1 names below are in `SP1Clean.Export.BootTables` unless qualified.

| Inspect | What the proof connects |
|---|---|
| [ExecutionPath](../SP1Clean/Semantics/Execution/ExecutionPath.lean) and [native shard realization](../SP1Clean/Export/NativeShardRealization.lean) | A PolyFun trace carries ordinary Sail steps and host transitions. Native Clean rows and balanced interactions recover that execution, including boundary conditions. |
| [Installation.Plan](../backends/arklib/CleanArkLib/InstallationPlan.lean) and [ledger evaluation](../backends/arklib/CleanArkLib/InstallationLedger.lean) | Public channel names and widths determine capacities. Evaluate each occurrence at its physical position, including verifier traffic, duplicates, vacant rows and occupied zero weights. |
| [Installation.Plan.holds_iff](../backends/arklib/CleanArkLib/InstallationChannels.lean) and [Parameters.capacity_eq](../backends/arklib/BootTables/ChannelLayout.lean) | Coefficients may change with the opening. The physical channel plan stays fixed. Edited-memory demand replaces the corresponding verifier traffic exactly once. |
| [GuardRead.satisfies_iff](../backends/arklib/BootTables/GuardRead.lean) and [Auxiliary.providers_iff](../backends/arklib/BootTables/ProviderChecks.lean) | Local tests and signed provider ledgers recover the original eight provider checks. Terminal tuples are determined from the opening. |
| [Channels.valid_iff](../backends/arklib/BootTables/Channels.lean) | Local checks and all exact balances are equivalent to ArkLib table satisfaction on **every** assignment. The local code checks rows, lookups, field and occurrence bounds and wiring. It never calls native execution or the full acceptance predicate. |
| [Committed.realizes](../backends/arklib/BootTables/Committed.lean) and [FieldReads.readSuffix_sound](../backends/arklib/BootTables/FieldReads.lean) | Valid data imply execution of this ELF on the decoded source suffix. |
| [CommittedChannels](../backends/arklib/CleanArkLib/CommittedChannels.lean) and [CommittedCheck](../backends/arklib/CleanArkLib/CommittedCheck.lean) | One failing channel bounds acceptance of all channels. VCVio charges a replay adversary for adapting the opening to the scan challenges. |
| [BytePlan.valid_iff_system](../backends/arklib/BootTables/BytePlan.lean) | Selecting the byte ledger and leaving all other ledgers in the scan preserves the exact relation, including on rejected openings. |

The reusable Clean interface is [`ChannelSource`](../ToClean/Air/ChannelSource.lean).
Its reader takes one message and returns a family of signed inputs at public
arities and capacities. A fixed public header can be checked separately, as
in the [committed memory](../backends/arklib/CleanArkLib/CommittedMemory.lean).
The two valid access sequences there share their endpoints. A stale read can
pass local checks yet fail the state channel. No SP1 or commitment definitions
are needed in the Clean interface.

The [neutral scan](../ToClean/Air/NeutralScan.lean) can replace the
denominator of a disabled slot by one. It requires a checked selector and
a zero signed weight at every disabled slot. This supports a smaller
[degree bound](../backends/arklib/CleanArkLib/NeutralBalance.lean) when a
bound on retained slots holds for all locally admissible openings. Both
ELF experiments below use the full physical capacities. Counting only
the active slots of honest traces would leave a soundness gap.

For this ELF there are 70 native channels and six additional ledgers for
the source memory, RAM edges, hint cuts, hint words, queue snapshot and
output blocks. The seventh provider ledger in the underlying relation ties
the edits to a sorted copy. The verifier builds that copy itself.
[`sortedCopy_balanced`](../SP1Clean/Export/BootChangeOrder.lean) discharges
the permutation for every input. Adjacent comparisons still run. An
independently supplied copy still requires the original balance check.

## Two experiments on the same data

**Reference.** Commit to the opening. Draw eight independent scan vectors.
The prover can see every scan challenge before choosing the response.
Verify the opening, run the local checks and evaluate each channel's formal
balance numerator. Coordinates can be shared between channels within a round.
An invalid fixed assignment that survives the local checks has at least one
unbalanced channel. Bounding that channel suffices, so there is no factor
of 76 in the error.

**Combined.** Use seven scans on the 75 remaining channels. After checking
the opening, run nine byte trials with fresh randomness. Each trial has the
following order.

1. Compress each tuple using five field challenges. Derive denominators
   `d` and signed weights `w` from the original byte ledger. Pad to 32,768
   positions with `d = 1` and `w = 0`.
2. Receive a full helper column `u`. The honest value is `w / d²`. Test
   that the sum of `d u` is zero and the pointwise residual
   `d (d² u − w)` vanishes. At a pole both contributions vanish. This gives
   [perfect completeness even at poles](../backends/arklib/CleanArkLib/LogUp/Algebra.lean).
3. After the helper is fixed, sample 16 batching fields. Use 15 Sumcheck
   rounds of individual degree at most five. Each six-coefficient message
   precedes its challenge. [The dense verifier](../backends/arklib/CleanArkLib/LogUp/Dense.lean)
   checks both endpoints and the final evaluation using the two original
   columns and the received helper. [The folds](../backends/arklib/CleanArkLib/LogUp/Fold.lean)
   agree with formal polynomial evaluation. There is no prover-supplied
   final value to trust.

[`Setup.replays`](../backends/arklib/BootTables/Practical.lean) proves acceptance
of the compiler's honest messages for every challenge tape. The combined
probability bound on this pin, `Setup.combined_of_sumcheck`, requires a
Sumcheck continuation with error at most `5 × 15 / p` for each false claim.
This is an explicit hypothesis. The [small signed lookup](../backends/arklib/CleanArkLib/LogUp/Lookup.lean)
exercises the same dense check without SP1.

For KoalaBear, `p = 2,130,706,433`. The [checked inequalities](../backends/arklib/BootTables/Errors.lean)
use integer arithmetic. The reference bound is `(25,003 / p)^8`. The combined
bound is at most `(5,055 / p)^7 + ((2 × 32,768 + 6 × 15) / p)^9`.
Each is at most `2⁻¹²⁸` under the stated hypotheses. Full disclosure binds
by equality. For a general commitment the reference theorem adds the square
root of the binding advantage of the explicit replay adversary. The error
concerns **acceptance together with a bad opening**, without conditioning on
acceptance.

## What it costs

The example uses 619,898 table fields, 80 edit fields, 12 queue fields, four
stream fields and nine controls. There are no public reply cursor positions
in this example. The six extra ledgers add 706 positions to the 48,422 native
ones. Of the 49,128 positions, 25,004 belong to SP1Byte.

| Cost for a complete run | Reference | Combined |
|---|---:|---:|
| Initial disclosed assignment | 620,003 | 620,003 |
| Assignment sent again at opening | 620,003 | 620,003 |
| Additional helper and polynomial fields | 0 | 295,722 |
| Total response fields | 620,003 | 915,725 |
| Verifier challenge fields | 280 | 569 |
| Direct scan positions across all rounds | 393,024 | 168,868 |
| Byte positions compressed in the interactive trials | 0 | 225,036 |

The [encodings](../backends/arklib/CleanArkLib/LogUp/Communication.lean)
round trip. Each byte proof contains a 32,768-field helper and 90
coefficient fields. Each trial also evaluates three dense multilinear
extensions. The table counts logical positions on a successful path.
They exclude local checks, column folds and machine-dependent runtime costs.
The combined check increases communication and still reads the entire
assignment. It demonstrates an interactive reduction with authenticated
source values. It gives no verifier speedup claim.

A [fixed PolyFun program](../ToClean/Gadgets/ByteChunkReads.lean) recovers
the tape in exactly `3q − 1` field reads for queue capacity `q`, with natural
subtraction. The first value field can never affect decoding. Five reads
suffice here. The lower bound concerns every adaptive program that reproduces
this projection on **all raw queues**, including malformed ones. For accepted
assignments [`accepted_family`](../backends/arklib/BootTables/FieldReads.lean)
bounds the number of distinct executing tapes by `p^b` when a reader
uses at most `b` field answers per accepting path on the release layout. Choosing
the program after seeing the assignment would allow it to return the answer
for free.

The reader assumes an available assignment. Its charge excludes verification,
opening and authenticating cells, answering a request and local computation.
It reads no transcript. An extractor allowed to return any witness for the
language may have no need to distinguish these two tapes.

## Limits

This model covers the [bounded native ISA and host interface](semantics.md).
It does not cover all RISC-V instructions or integrate the separate Keccak
accelerator into the boot shard. The interaction reveals the witness.
It gives no zero knowledge, succinct opening, Fiat–Shamir theorem, or proof
of equivalence with the deployed SP1 verifier or SDK. The [Rust comparisons](export.md)
are executable compatibility evidence. They establish no verified lowering.
