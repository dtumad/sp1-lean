import SP1Clean.Export.SpatialReadCompilation
import SP1Clean.Export.MixedInstructionCapacity

/-! # Original instruction fetchers on the spatial resource witness

The cumulative witness evaluates the same ordinary and ECALL ledgers as the instruction
compiler, including disabled fetches. Their independently padded Byte costs share one
reservation with RAM, aligned WRITE words and HINT_READ transfers.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory WriteSourceRegistry
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

/-- The 25 ordinary CPU tables followed by ECALL at their installed positions. -/
def instructionTables (w : EnsembleWitness (withCumulativeResources ctx)) : List (Table F) :=
  WriteMixedSourceTables.instructionFetchers (fun id => originalTable ctx w (publisherIndex id))

/-- On every prior channel the 26 physical instruction tables have the literal mixed compiler ledger. -/
theorem Block.Placed.instruction_ledger {w : EnsembleWitness (withEventCounter ctx)} {b : Block} {original : Source → Table F}
    (placed : b.Placed w original) (registered : ∀ id, (original id).component = AccessInventory.original id)
    (ch : RawChannel F) (keep : ch ≠ readbackChannel.toRaw) :
    ((instructionTables (accountReads w)).flatMap (·.interactionsWith ch)) =
      ((WriteMixedSourceTables.instructionFetchers original).flatMap (·.interactionsWith ch)) := by
  have same (id : Source) := publisher_ledger ctx (accountReads w) id (original id) (registered id)
    ((cumulative_original_cells ctx w (publisherIndex id)).trans (placed.publisher_cells id)) ch keep
  simp only [instructionTables,WriteMixedSourceTables.instructionFetchers,List.flatMap_append,List.flatMap_map,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg₂ List.append (List.flatMap_congr fun id _ => same (.ordinary id)) (same (.host .ecall))

/-- Complete Byte traffic on the 35 installed instruction, RAM and read tables. -/
noncomputable def instructionAndReadByteSites (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) : ℕ :=
  ((sharedByteSlots ctx w).map (fun i => (w.tables[i.val].interactionsWith byte).length)).sum +
    ((hintReadTables w).flatMap (·.interactionsWith byte)).length +
    ((instructionTables w).flatMap (·.interactionsWith byte)).length +
    (((openingSlot ctx).table w).interactionsWith byte).length

/-- The physical instruction, HINT_READ, aligned WRITE, quiet opening and touched RAM tables occupy at
most this many Byte sites on the single witness constructed by the spatial compiler. -/
theorem Block.Placed.byte_reservation
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (keys : List ℕ)
    {base : EnsembleWitness (withEventCounter ctx)} {b : Block} :
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      ⟨execution.1.1.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native),execution.1.2⟩
    b.Placed base (WriteMixedSourceTables.sourcesForKeys run routed data hint keys) →
    CumulativeByteReservation base →
    HintReadRows (ctx := ctx) (events := events) (base.tables.map Table.table) run.1 data →
    let w := accountReads base
    instructionAndReadByteSites ctx w ≤ 1024983040 := by
  intro run placed reserved hints w
  unfold instructionAndReadByteSites
  have previous := reserved.with_hint_reads execution.1.1 preset hints
  have physical := placed.instruction_ledger (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys) byte
    (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq))
  have fetches := (WriteMixedSourceTables.instruction_reservation routed data hint keys execution.1 preset).2
  change ((instructionTables w).flatMap _) = _ at physical
  rw [physical,opening_byte_ledger,List.length_nil,Nat.add_zero]
  change _ ≤ 496500736 + 0 * 2^28 at previous
  exact (Nat.add_le_add previous fetches).trans_eq (by decide)

end SP1Clean.Export.NativeShard.SpatialReads
