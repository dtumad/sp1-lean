# One committed opening for an ELF

A one-byte hint chooses whether this guest executes an ADDI. Both branches
publish the single byte `[42]` and halt with exit code zero. The public statement
cannot tell them apart. The 17- and 18-event traces here check output bytes and
declared commitment words separately. Commitment word zero is set to 42.
For an SDK digest check, see the [separate Rust guest](examples.md#a-compiled-sp1-guest-with-public-output).
**The bad event is acceptance of an invalid assignment or of an assignment
whose decoded tape fails to execute this file.** The probability bound applies
to this joint event. It allows a verifier to err on individual runs.

This example follows the [bounded execution semantics](semantics.md) through
Clean's constraints, ArkLib's table relation and two randomized checks. Start
with [the counter and two-cell memory](machine-tables.md) for smaller examples
using the same interfaces.

## A result to check first

Fix an installation and a tape. In either experiment, some prover can
get an opening with that tape accepted with probability **strictly above
`2⁻¹²⁸`** if and only if a satisfying public table assignment has that
tape. An honest prover with such an assignment succeeds with probability
one. A single accepting replay cannot establish the claim.

[The language proof](../backends/arklib/BootTables/Language.lean) applies
to any property of the opened assignment. For the tape property, follow
`Practical.Setup.same_tapes` to `reference_above_iff` and
`combined_above_iff`. These equivalences are about the existence of a satisfying
assignment. To relate them to execution, follow the implications in order.

1. A successful compilation gives a strategy above the threshold by `above_of_compiled`.
2. Success above the threshold implies execution of the same ELF on that tape by `executes_of_above`.

The second implication does not prove that all executions fit a small layout.
See [what the verifier knows](#what-the-verifier-knows) for the capacity distinction.

## Check the reusable pieces first

From the repository root, this one target needs the pinned Lean dependencies.
It imports no SP1 model, Sail code, Circom adapter or Rust exporter.

```sh
# On a cold checkout, fetch the Mathlib cache for the standalone package once.
(cd backends/arklib && lake exe cache get)
(cd backends/arklib && lake --no-cache build --wfail --iofail CleanArkLibTest.Protocols)
```

[The index](../backends/arklib/CleanArkLibTest/Protocols.lean) covers three independent questions.

* **Which interactions must be bound?** The [two-cell memory](../backends/arklib/CleanArkLibTest/Memory.lean)
  includes verifier traffic. A stale read breaks the state channel. The
  [commitment test](../backends/arklib/CleanArkLibTest/CommittedCheck.lean) shows
  how a prover can choose a different opening for each challenge.
* **What does a signed lookup check?** The [lookup](../backends/arklib/CleanArkLibTest/LogUp.lean)
  needs a provider count of two. `above_error_iff` proves that an adaptive
  prover can exceed `18 / |F|` in one interactive trial precisely when the
  original Clean interactions balance, for a field larger than 18. The
  [channel tests](../backends/arklib/CleanArkLibTest/ChannelSource.lean)
  cover a late counter, a false mask and a compression collision.
* **What is being charged?** The [two-tape extractor](../backends/arklib/CleanArkLibTest/Extraction.lean)
  fixes its program before seeing the output. Choosing a program afterwards
  would allow a zero-cost answer.

## Run the example

Use the pinned toolchain and [prepare the model and dependencies](contributing.md).
From the repository root, check the [standalone proof](../scripts/examples/BootRelease.lean).
Its only import is `BootTables`. It needs no test fixtures or Rust build.

```sh
python3 scripts/run_bounded.py build BootTables
python3 scripts/run_bounded.py --lib BootTables --gib 10 scratch scripts/examples/BootRelease.lean
```

Starting with a scan whose acceptance probability exceeds the error threshold,
follow `same_tapes` and `executes_of_above` to an execution. Then
`Public.elf_executes_iff` gives a satisfying assignment for the **same tape**
under the release layout. `Setup.preset` derives the required bound from the
loader and setup checks.

To exercise the [implementations](../scripts/examples/BootProtocol.lean), build
the test inputs and run the longer replay. It uses fixed coins, so it cannot
establish the probability hypothesis.

```sh
python3 scripts/run_bounded.py build SP1CleanTest.Alignment.Core.BootProtocol SP1CleanTest.Alignment.Core.ByteMutation
python3 scripts/run_bounded.py --timeout 2400 --gib 10 --expect "PASS committed boot" run lake env lean --run scripts/examples/BootProtocol.lean
```

The first test uses a separate
[eight-call guest](../SP1CleanTest/Alignment/Core/ByteMutation.lean). It changes
one SP1Byte push for `(6, 0, 16, 0)` from 240 to 239. The ordered list of 3,255
keys and all 1,676 zero-weight positions stay fixed. The exact residual is
−1 and a fixed scan detects it. This isolates the signed balance check.

The [ELF replay](../SP1CleanTest/Alignment/Core/BootProtocol.lean) then installs
one public policy, compiles `[[0]]` and `[[1]]` and checks both verifiers.
It checks the result and the two reads on each branch against both the
encoded opening and VCVio’s instrumented run. It also tests an invalid start marker, a change
to an unused RAM value, a different opening of a disclosed assignment and a forged round polynomial.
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
  per-family bounds are conservative. For instance, the snapshot budget
  alone is `2^26`. The [checked impossibility example](../SP1CleanTest/Alignment/Core/BootProtocol.lean)
  shows that no `Practical.Setup releaseLayout elf` can satisfy the scan's
  degree bound of 25,003. A separate public layout is essential here.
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
| [Installation.Plan](../backends/arklib/CleanArkLib/InstallationPlan.lean) and [ledger evaluation](../backends/arklib/CleanArkLib/InstallationLedger.lean) | Public port counts, interactions per row and table capacities determine the physical plan. Evaluate each occurrence at its physical position, including verifier traffic, duplicates, vacant rows and occupied zero weights. |
| [Installation.Plan.holds_iff](../backends/arklib/CleanArkLib/InstallationChannels.lean) and [Parameters.capacity_eq](../backends/arklib/BootTables/ChannelLayout.lean) | Coefficients may change with the opening. The physical channel plan stays fixed. Edited-memory demand replaces the corresponding verifier traffic exactly once. |
| [GuardRead.satisfies_iff](../backends/arklib/BootTables/GuardRead.lean) and [Auxiliary.providers_iff](../backends/arklib/BootTables/ProviderChecks.lean) | Local tests and signed provider ledgers recover the original eight provider checks. Terminal tuples are determined from the opening. |
| [Channels.valid_iff](../backends/arklib/BootTables/Channels.lean) | Local checks and all exact balances are equivalent to ArkLib table satisfaction on **every** assignment. The local code checks rows, lookups, field and occurrence bounds and wiring. It never calls native execution or the full acceptance predicate. |
| [Committed.realizes](../backends/arklib/BootTables/Committed.lean) and [FieldReads.readSuffix_sound](../backends/arklib/BootTables/FieldReads.lean) | Valid data imply execution of this ELF on the decoded source suffix. |
| [CommittedChannels](../backends/arklib/CleanArkLib/CommittedChannels.lean) and [CommittedCheck](../backends/arklib/CleanArkLib/CommittedCheck.lean) | One failing channel bounds acceptance of all channels. For an adaptive opening, VCVio bounds false acceptance by the fixed error plus the square root of a replay adversary's binding advantage. |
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

## What the signed sum means

[The ledger adapter](../backends/arklib/CleanArkLib/LogUp/Ledger.lean)
preserves each tuple and its signed weight in physical order. The byte
completeness proof uses ArkLib’s [grouping theorem](https://github.com/Verified-zkEVM/ArkLib/blob/13a22165eb8e76a1b2e9e4b52ec814459071f1d8/ArkLib/Data/List/NetMult.lean)
to cancel equal keys. In particular, division by a fixed denominator
is additive in the weight, including at a pole.

There is also an exact [logarithmic-derivative identity](https://github.com/Verified-zkEVM/ArkLib/blob/13a22165eb8e76a1b2e9e4b52ec814459071f1d8/ArkLib/Data/Polynomial/LogDerivative.lean).
Encode a width-four key as `v₀ + v₁ Y + v₂ Y² + v₃ Y³`. Sum
`weight / (X − key(Y))` over all occurrences. With both variables formal,
the sum vanishes exactly when the ledger balances. This works at any fixed
width. [`Channels.satisfies_iff_logDerivative`](../backends/arklib/BootTables/Channels.lean)
gives the equivalence for the entire public table system, retaining the local
checks and count bounds.

Specializing the key to a field element can lose information. The
[two-key regression](../backends/arklib/CleanArkLibTest/ChannelSource.lean)
maps distinct keys with weights +1 and −1 to zero. The compressed sum
vanishes while the exact sum is nonzero. The verifier below samples
independent coefficients for its linear projection and accounts for its
error separately. The [LogUp proposal](https://github.com/Verified-zkEVM/ArkLib/pull/1341)
informs the design. The build uses the two upstream results above and
the pinned interactive Sumcheck API.

## Two experiments on the same data

**Reference.** Commit to the opening. Draw eight independent scan vectors.
The prover can see every scan challenge before choosing the response.
Verify the opening, run the local checks and evaluate each channel's formal
balance numerator. Coordinates can be shared between channels within a round.
An invalid fixed assignment that survives the local checks has at least one
unbalanced channel. Bounding that channel suffices, so there is no factor
of 76 in the error.

Now give the same two keys weights `a` and `−1`. On the challenge family
`(t, t − 1)`, the numerator is `a − t`. A prover free to choose `a` last
can always pass, even though no count makes the ledger valid. A separate
test shows why a Boolean mask cannot be trusted to skip entries. The
separate [masked circuit](../ToClean/Air/NeutralScan.lean) derives the
selector from the weight. The ELF bounds below charge every physical site.

**Combined.** Use seven scans on the 75 remaining channels. After checking
the opening, run nine byte trials with fresh randomness. Each trial has the
following order.

1. Compress each tuple using five field challenges. Derive denominators
   `d` and signed weights `w` from the original byte ledger. Pad to 32,768
   positions with `d = 1` and `w = 0`.
2. Receive a full helper column `u`. The honest value is `w / d²`. The target
   identities require the sum of `d u` to be zero and each residual
   `d (d² u − w)` to vanish. At a pole both contributions vanish, giving
   [perfect completeness even at poles](../backends/arklib/CleanArkLib/LogUp/Algebra.lean).
3. After the helper is fixed, sample 16 batching fields. Test a random linear
   combination of the identities using 15 Sumcheck
   rounds of individual degree at most five. Each six-coefficient message
   precedes its challenge. [The dense verifier](../backends/arklib/CleanArkLib/LogUp/Dense.lean)
   checks both endpoints and the final evaluation using the two original
   columns and the received helper. [The folds](../backends/arklib/CleanArkLib/LogUp/Fold.lean)
   agree with formal polynomial evaluation. There is no prover-supplied
   final value to trust.

[`Setup.replays`](../backends/arklib/BootTables/Practical.lean) proves acceptance
of the compiler's honest messages for every challenge tape.
[`Setup.verify_iff`](../backends/arklib/BootTables/Interactive.lean) compares
all transcripts, including dishonest ones, with the decision of ArkLib's
interactive Sumcheck verifier. [`Play.run_le`](../backends/arklib/CleanArkLib/LogUp/Interactive.lean)
supplies the false-claim bound for each continuation. [`Setup.combined`](../backends/arklib/BootTables/Interactive.lean)
uses this theorem and has no remaining Sumcheck hypothesis. The prover can
adapt later messages to its history. `Setup.combined_complete` derives the
probability-one result from a successful compilation and perfect correctness
of the commitment. The [small signed lookup](../backends/arklib/CleanArkLib/LogUp/Lookup.lean)
exercises the same dense check without SP1.

The [outer game](../backends/arklib/CleanArkLib/LogUp/Combined.lean) is a
VCVio probabilistic computation. It stops if the opening or direct scan fails.
After that prefix it runs all nine trials. The ArkLib verifier equivalence
applies to each Sumcheck transcript inside a trial. The complete game has
no ArkLib protocol encoding or Fiat–Shamir compiler here.

For KoalaBear, `p = 2,130,706,433`. The [checked inequalities](../backends/arklib/BootTables/Errors.lean)
use integer arithmetic. The reference bound is `(25,003 / p)^8`. The combined
bound is at most `(5,055 / p)^7 + ((2 × 32,768 + 6 × 15) / p)^9`.
Each is at most `2⁻¹²⁸` under the stated hypotheses. Full disclosure binds
by equality. For a general commitment, `Setup.reference_le` and
`Setup.combined_le` add the square root of the binding advantage of the
explicit replay adversary. The error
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

## What the extractor reads

The [fixed adaptive program](../ToClean/Gadgets/CheckedByteChunkReads.lean)
uses the public queue capacity `q`. Clean checks that the occupied slots form
a prefix and a nonempty encoding starts with a chunk marker. Starting at
the second slot, the reader asks for the data bit. A byte needs its value.
A zero bit needs the live flag to distinguish a marker from padding. The
first padding slot ends the scan. Only an empty tail requires the first
live flag, to distinguish `[]` from `[[]]`.

The minimum worst-case budget depends on which inputs must decode correctly
and whether the program can change its next address after seeing an answer.

| Capacity | Canonical, adaptive | Canonical, fixed addresses | All raw inputs |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 2 |
| 2 | 3 | 4 | 5 |
| `q ≥ 3` | `2(q − 1)` | `3q − 2` | `3q − 1` |

`Reader.decodeChecked_cost` bounds every sequence of answers.
`Reader.decodeChecked_reads` counts the requests on each checked input.
If `q > 0` and the tape has `L` tokens, counting both bytes and markers,
the scan reads two fields at each of `min(q − 1, max(1, L))` slots.
It asks for one more field when `L ≤ 1`. In the example both tapes fill
the two slots with a marker and a byte. The reader asks for the second
data bit at index 5 and the byte value at index 3 of the disclosed vector,
using zero-based indices. `Opening.queueCell_eq` proves that each indexed
read agrees with the typed assignment.

`Reader.canonical_budget_iff` proves optimality over **all canonical queues**
at each capacity. On a full tape with one chunk of zero bytes, changing a
byte to one changes only its value field. Turning that byte into a marker
changes only its data bit. Both changes affect the tape, so an adaptive
program must read both fields of every byte on this same input. At capacity
two a separate argument forces three reads. Five different tapes use only
zeros and ones, so two adaptive questions distinguish at most four of them.
Kraft's inequality gives a stronger result for this family. Since the answers
must distinguish the tapes, their sequences form a prefix-free binary code.
The lengths sum to at least 12. The reader pays 3, 3, 2, 2 and 2 on
`[]`, `[[]]`, `[[], []]`, `[[0]]` and `[[1]]` respectively
(`binaryTapes_lower` and `decodeChecked_binaryTapes`). This sum is optimal
for those five equally weighted inputs. Other distributions can favor
reading a different field first.

[`checked_budget_iff`](../backends/arklib/CleanArkLib/Extraction.lean) transfers
the minimum worst-case budget (three at capacity two) to fixed ArkLib programs
when all queues occur as outputs and the protocol has a transcript.
[`Opening.readEncoded_canonical_budget_iff`](../backends/arklib/BootTables/Opening.lean)
allows queries anywhere in the disclosure. The minimum stays the same
when only the queue must be canonical. The other fields are unrestricted,
so any read outside the queue can be answered by copying a queue cell.
The lower bound concerns all canonical queues. The guest can restrict
which queues satisfy the tables.

At capacity two the only tapes without bytes are `[]`, `[[]]` and `[[], []]`.
[`FieldReads.oneByte?`](../backends/arklib/BootTables/Extraction.lean) runs
the public claim on those tapes before it sees the opening. If none reaches
HALT, any satisfying assignment contains a single chunk of one byte.
Reading the second value cell recovers that byte. This test needs up to
three bounded executions outside the field count. If any run reaches HALT
or the capacity differs, the test declines and the general reader remains
available.

[`Setup.combined_recovery_iff`](../backends/arklib/BootTables/Language.lean)
lets us require an extra property along with the execution target at the
same error bound exactly when all satisfying assignments have that property.
`Setup.oneByte_extraction` applies this to both the direct result and the
writer output of the selected program, with exactly one field request. If two distinct tapes can each cross
the error threshold, `Setup.oneByte_budget_iff` proves this is optimal among
fixed deterministic programs allowed to read any field of the opening.
With no requests a program must return the same tape on both. This lower
bound requires recovering the opening's own suffix.

The [replay](../SP1CleanTest/Alignment/Core/BootProtocol.lean) selects the
program once and compiles both `[[0]]` and `[[1]]`. It checks the three
address lists `[3]`, `[5, 3]` and `[0, 1, 3, 5]` for the selected, adaptive
and fixed readers on each opening. The example instantiates the theorem
conditionally on successful selection and both compilations. The replay
checks those premises at runtime.

What if every canonical input must produce the same list of addresses?
`Reader.canonical_fixed_budget_iff` gives the exact cost. The full tape
forces every data bit and byte value after the first marker. A run of
empty chunks can end at any slot. Adding one more empty chunk changes
only that slot's live flag, so the list must also cover every live flag.
[`Reader.decodeFixed`](../ToClean/Gadgets/ByteChunkReads.lean) visits each
of these fields once in a fixed order. At capacity five,
[`[[1, 2], []]` and `[[1], [2]]`](../backends/arklib/CleanArkLibTest/Extraction.lean)
both cost eight adaptive reads, but the addresses differ. The fixed schedule
uses thirteen on both. The theorem gives no timing or zero-knowledge guarantee.

The [raw reader](../ToClean/Gadgets/ByteChunkReads.lean) returns the value of
`opened` even on malformed inputs. It makes exactly `3q − 1` requests.
Only the first byte value is irrelevant in general.
[`Opening.readEncoded_budget_iff`](../backends/arklib/BootTables/Opening.lean)
shows that even a reader allowed to query **any** of the 620,003 fields needs
five in the worst case on **all raw openings**. It reads both live flags,
the second byte and both chunk markers. The proof reindexes a PolyFun
program through the distinct addresses of the three columns. On arbitrary
raw inputs we can fill every unrelated address with a copy of a single
queue field. All three programs make zero requests at capacity zero.

For an ELF within the release preset,
[`accepted_family`](../backends/arklib/BootTables/FieldReads.lean)
bounds the number of distinct executing tapes by `p^b`. One fixed reader must recover
the tape of **every satisfying `releaseLayout` assignment** using at most `b` field answers
on each such assignment. Release completeness supplies an assignment for each executing
tape. A reader that only works on a smaller installation can miss some of them. The
[two-branch test](../backends/arklib/CleanArkLibTest/Extraction.lean)
repeats the [FRI regression](https://github.com/dtumad/ArkLib/blob/d4a8f12e917c8095df869fe966baa638db8ec810/ArkLibTest/ProofSystem/Fri/UniformKnowledgeSoundness.lean#L72-L105)
with a different source of free information. In FRI the statement and
transcript can determine the program. Here a program chosen after seeing
the output queue can return the answer for free. A fixed program on a
lawful access interface requires information about the output even to
distinguish these two tapes.

The reader assumes an available assignment. Its charge excludes verification,
opening and authenticating cells, answering a request and local computation.
It reads no transcript. An extractor allowed to return any witness for the
language may have no need to distinguish these two tapes.

## What ArkLib extracts

[`Setup.combined_extraction`](../backends/arklib/BootTables/Interactive.lean)
puts the read budget and the statistical bound in one theorem. Fix any
adaptive strategy. The probability that the combined protocol accepts
and either the opened assignment is invalid or the reader fails to
recover a single executing tape for every transcript and pair of query
logs is at most `2⁻¹²⁸`. Every path meets the read bound above.
It assumes the opened data are available, with no assumption that they
are valid. With a general commitment, `Setup.combined_extraction_le`
adds the same binding loss as `Setup.combined_le`. Authentication of the
opening is a premise of the verifier's decision and has no assigned price.

[`FieldReads.run_checked_encoded`](../backends/arklib/BootTables/Extraction.lean)
identifies the result and cost recorded by VCVio's writer with those of the
adaptive program querying the encoded fields. This holds even on malformed
openings. For valid assignments, `FieldReads.runWithCost_checked` identifies
the tape with the actual suffix and the charge with the formula above.
`FieldReads.recovered_iff` proves that requiring recovery of this executing
tape at this exact cost preserves the original success condition.

[`Setup.measured_tapes_iff`](../backends/arklib/BootTables/Language.lean) gives
the corresponding statement about the two experiments. Some strategy makes
the joint probability of acceptance and a given writer result `(hs, b)` strictly
greater than `2⁻¹²⁸` exactly when some strategy crosses that threshold on
tape `hs` in the reference scan and `b` is its adaptive read count. This
probability includes rejected runs in the sample space. It says nothing
about how to find the strategy or the cost of verification.

The specification names the raw suffix directly to cover protocols with
no possible transcript. The extractor runs just the adaptive program.
The raw reader remains available separately. `run_eq` and `run_encoded`
give its behavior on all assignments, and `output_budget_iff` gives its
exact budget in ArkLib whenever a transcript exists.

`FieldReads.knowledge_checked` and `FieldReads.knowledge` apply to ArkLib's
plain nonadaptive game. The adversary's output witness is the entire assignment.
The event that the verifier accepts, the assignment satisfies the relation
and extraction fails has probability zero. The program charges field requests
once the assignment is available. It cannot retrieve a hidden assignment
from a commitment. The statistical loss for accepting a bad assignment
belongs to the randomized checks above.

The [fixed-program interface](../backends/arklib/CleanArkLib/ToArkLib/UniformKnowledgeSoundness.lean)
fixes one program across statements, transcripts, outputs and query logs.
The [SP1 specialization](../backends/arklib/BootTables/Extraction.lean) fixes the
public ELF claim and layout first. They determine the queue capacity, program
and budget. One reader then works for every opening, transcript and query log
of that installation. Because it ignores the logs, the same reader also realizes
the upstream measured API at the stated cost. See
[the dependency boundary](agents/lean-sail-notes.md) for the two extensions
awaiting upstream support.

## Limits

This model covers the [bounded native ISA and host interface](semantics.md).
It does not cover all RISC-V instructions or integrate the separate Keccak
accelerator into the boot shard. The interaction reveals the witness.
It gives no zero knowledge, succinct opening, Fiat–Shamir theorem, or proof
of equivalence with the deployed SP1 verifier or SDK. The [Rust comparisons](export.md)
are executable compatibility evidence. They establish no verified lowering.
