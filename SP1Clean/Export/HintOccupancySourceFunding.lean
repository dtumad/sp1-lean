module

public import SP1Clean.Native.Operations.HintOccupancySource
public import SP1Clean.Export.FixedHintCapacity
public import SP1Clean.Proofs.Completeness.WriteWitnessAllocationCapacity
public import ToClean.Air.StaticReadCounts

/-! # Constructing and funding the incoming hint occupancy source

Parent requests come from every actual allocation step, including intermediate nodes in
a multi-hint reply. A source pointer is resolved against the public suffix inventory.
The counted provider keeps its one physical site per padded row regardless of demand.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.HintOccupancy
open Circuit Air.Flat Machine Semantics Semantics.HintQueue TraceGen FormalModel.Shard
open WriteEffects.Witness HintNodeOccupancy

/-- Incoming occupancies requested by the literal parent pointers of the collected node rows. -/
@[expose] def sourceReads (hints : List Bytes) (entries : List Entry) : List (Receipt SP1Field) :=
  incomingReads hints ((inputs entries).nodes.map fun r => Address.toNat r.node.node.tail)

/-- The native resource limits imply that the complete incoming suffix inventory is encodable. -/
theorem sourceEncodable_of_admissible {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) : SourceEncodable source.host.io.hints := by
  have count := run.2.2.2.1 .liveHints
  have bytes := run.2.2.2.1 .liveHintBytes
  change source.host.io.hints.length ≤ SP1Prime - 1 at count
  change (source.host.io.hints.map List.length).sum ≤ SP1Prime - 1 at bytes
  exact ⟨count.trans_lt (by decide),bytes.trans_lt (by decide)⟩

variable {image : ProgramImage} {src dst : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image src dst events)

/-- Allocate the request multiplicities on the fixed source rows from the same execution's
native node inputs. Empty and repeated parent reads use the ordinary counted provider. -/
@[expose] def sourceTableFor (hints : List Bytes) (entries : List Entry) (data : ProverData SP1Field) (fits : SourceEncodable hints) : Table SP1Field :=
  (HintNodeOccupancy.sourceTable hints).countedPayload channel
    (fun r allowed _ => (source_sound _ r allowed).1) (source_height_bound _).2
    (sourceReads hints entries) (incomingReads_covered fits _) data

/-- The physical source pays its complete share of the lookup on genuine node inputs. -/
theorem sourceTableFor_checked (entries : List Entry) (data : ProverData SP1Field) :
    let t := sourceTableFor src.host.io.hints entries data (sourceEncodable_of_admissible run)
    t.component = HintNodeOccupancy.source src.host.io.hints ∧ t.Constraints ∧ t.Guarantees ∧
      (t.interactionsWith channel.toRaw).length = (HintNodeOccupancy.sourceTable (p := SP1Prime) src.host.io.hints).height ∧
      LogUpBalanced (t.interactionsWith channel.toRaw ++ (sourceReads src.host.io.hints entries).map channel.pulledValue) := by
  exact ⟨rfl,(HintNodeOccupancy.sourceTable src.host.io.hints).countedPayload_checked channel
    (fun r allowed _ => (source_sound _ r allowed).1) (source_height_bound _).2
    (sourceReads src.host.io.hints entries) (incomingReads_covered (sourceEncodable_of_admissible run) _) data⟩

include run in
/-- The incoming provider and a pull and publication per separately padded fresh-node row
fit together at the native limits, including the fixed zero root and every padding row. -/
theorem occupancy_sites_fit (readers : WriteAllocation.Readers) {entries : List Entry}
    (collected : native? image src events readers = some entries) :
    (HintNodeOccupancy.sourceTable (p := SP1Prime) src.host.io.hints).height +
      2 * WitnessGeneration.demandHeight (inputs entries).nodes.length < SP1Prime := by
  have cap := run.fixed_hint_capacity (by decide)
  have small := (HintQueue.sourceTable (p := SP1Prime) src.host.io.hints).length_le_height.trans
    (cap.2.2.2.1.trans cap.2.2.2.2.2.1)
  rw [cap.1] at small
  have fixed := (source_height_bound (p := SP1Prime) src.host.io.hints).1
  have dynamic := WitnessGeneration.demandHeight_le_pow
    ((native_node_count run readers collected).trans (native_word_capacity run readers collected))
  have room : 2^29 + 2 + 2 * 2^29 < SP1Prime := by decide
  omega

end SP1Clean.Export.HintOccupancy
