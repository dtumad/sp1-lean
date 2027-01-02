import CleanArkLib.CommittedCounter
import CleanArkLib.CommittedSlots
import CleanArkLib.CommittedMemory
import CleanArkLib.NeutralBalance
import SP1Clean.Export.BootRamIntervals
import ToClean.Gadgets.TablePadding
import ToClean.Gadgets.PrefixSelection
import SP1Clean.Export.BootHintPorts
import SP1Clean.Export.BootRamPatch
import SP1Clean.Export.BootRamShape
import SP1Clean.Export.BootRamPartition
import SP1Clean.Export.BootRamBytes
import SP1Clean.Export.BootRamTarget
import SP1Clean.Export.BootRamSupport
import SP1Clean.Export.BootRetirement
import SP1Clean.Export.BootRamCells
import SP1Clean.Export.ShardMemoryHandoffs
import SP1Clean.Export.ShardMemoryInitialization
import SP1Clean.Export.ShardMemoryFreshness
import SP1Clean.Native.Chips.Keccak.PhysicalRounds
import SP1Clean.Proofs.Completeness.KeccakCertified
import SP1Clean.Soundness.KeccakDispatch
import SP1Clean.Export.BootChangePorts
import BootTables
import SP1Clean.Export.ElfBoot
import SP1Clean.Export.ShardMemoryHistory
import SP1Clean.Export.BoundaryPayloadPartition
import SP1Clean.Export.ElfMachineKey
import SP1Clean.Export.ShardMemoryAllocation
import SP1Clean.Export.ShardCoreRecords
import SP1Clean.Proofs.Completeness.SparseInstructionTables
import SP1Clean.Proofs.Completeness.SparseHintWordInputs
import SP1Clean.Proofs.Completeness.BatchBoundaryPayload
import SP1Clean.Export.SpatialTapeStatement
import SP1Clean.Export.HintOccupancyCompilation
import SP1Clean.Export.HintOccupancyReplay
import SP1Clean.Proofs.Completeness.WritePlacementCapacity
import SP1Clean.Proofs.Completeness.WriteWindowTape
import SP1Clean.Export.InstalledBoundaryGrowth
import SP1Clean.FormalModel.Contracts.StockPublicOutput
import SP1Clean.Semantics.Resources.HintQueuePeaks
import Lean
import SP1Clean.Export.InstalledBumpTables
import SP1Clean.Export.WriteProbeCapacity
import SP1Clean.Export.WriteObservationAssembly
import SP1Clean.Proofs.Completeness.WriteAllocationStore
import SP1Clean.Proofs.Completeness.WriteAllocationWordTables
import SP1Clean.Proofs.Completeness.WriteWitnessAllocationCounts
import SP1Clean.Export.WriteInstalledAllocations
import SP1Clean.Proofs.Completeness.WriteNativeBlockBalance
import SP1Clean.Export.WriteJointObservation
import SP1Clean.Export.NativeShardCompilation
import SP1Clean.Export.NativeMixedEventCounter
import SP1Clean.Export.NativeReadCapacity
import SP1Clean.Proofs.Operations.CumulativeLedgers
import SP1CleanTest.Alignment.Core.ReadBudget
import SP1CleanTest.Alignment.Core.EventBudget
import SP1CleanTest.Alignment.Core.ProgramEventBudget
import SP1Clean.Export.WriteByteLedger
import SP1Clean.Export.WriteByteProviderInstallation
import SP1Clean.Export.WriteInstalledHostExit
import SP1Clean.Export.WriteControlLedgers
import SP1Clean.Export.WriteRealizedTranscript
import SP1Clean.Proofs.Completeness.HintHandlerPadding
import SP1Clean.Export.WriteAllocationStoreUnique
import SP1Clean.Export.WriteDirectLanes
import SP1Clean.Export.WriteHookCallBuffers
import SP1Clean.Export.HintSnapshotCapacity
import SP1Clean.Export.WriteObservationReadBuild
import SP1Clean.Export.WriteObservationReads
import SP1Clean.Export.WriteObservationByte
import SP1Clean.Export.WritePhysicalCuts
import SP1Clean.Export.HintSnapshotWalk
import SP1Clean.Export.WriteBoundaryDemand
import SP1Clean.Export.WriteMixedReadFunding
import SP1Clean.Export.WritePhysicalRouting
import SP1Clean.Proofs.Completeness.WriteDestination
import SP1Clean.Proofs.Completeness.MixedMemoryPosts
import SP1Clean.Proofs.Completeness.WriteDispatchTable
import SP1Clean.Proofs.Completeness.MixedMemorySyscall
import SP1Clean.Export.WriteStreamCapacity
import SP1Clean.Proofs.Completeness.HintQueueSnapshot
import SP1Clean.Proofs.Completeness.WritePacketHandoff
import SP1Clean.Proofs.Completeness.WriteBufferTables
import SP1Clean.Proofs.Completeness.MemoryVersionHistory
import SP1CleanTest.Alignment.Core.MixedStateBumpEdges
import SP1Clean.Soundness.Shard.Contract
import SP1Clean.Proofs.Completeness.PublicHeader
import SP1Clean.Proofs.Completeness.MixedAccessFrontier
import SP1Clean.Proofs.Completeness.MixedInstructionBuckets
import SP1Clean.Proofs.Completeness.WriteObservations
import SP1Clean.Export.InstalledVerifierCapacity
import SP1Clean.Proofs.Completeness.HistoricalHintCapacity
import SP1Clean.Soundness.HostRegisteredCalls
import SP1Clean.Export.ShortShardChain
import SP1CleanTest.Alignment.Core.FixedRamCapacity
import SP1CleanTest.Alignment.Core.SparseWriteCapacity
import SP1Clean.Proofs.Completeness.WriteQuietReceiptBalance
import SP1Clean.Export.WriteQuietCapacity
import SP1Clean.Export.NativeCumulativeCompilation
import SP1Clean.Export.SpatialCumulativeResources
import SP1Clean.Export.CumulativeProjection
import SP1Clean.Proofs.Completeness.CumulativeTables
import SP1Clean.Export.MixedInstructionCapacity
import SP1Clean.Proofs.Completeness.OrderedMemoryGapFunding
import SP1Clean.Export.OrderedRamCapacity
import SP1Clean.Export.SpatialReadCompilation
import SP1Clean.Proofs.Completeness.InstalledProgramFetches
import SP1Clean.Proofs.Completeness.MixedSyscallFetches
import SP1Clean.Export.SpatialFundedInstructionCapacity
import SP1Clean.Export.SpatialReadCompleteness
import SP1Clean.Export.SpatialHostResourceSoundness
import SP1Clean.Export.SpatialAllocationCompleteness
import SP1Clean.Export.SpatialAllocationPeaks
import SP1Clean.Export.SpatialAllocationSoundness
import SP1Clean.Export.SpatialHostBoundaryChecks
import SP1Clean.Export.SpatialHostResourceCompleteness
import SP1CleanTest.Alignment.Core.HintWriteBudget
import SP1Clean.Export.NativeShardCompleteness
import SP1Clean.Export.NativeShardRealization
import SP1Clean.Export.SparseFixedBlock
import SP1Clean.Export.SpatialChannelCount
import SP1Clean.Export.SpatialQuietOpeningSoundness
import SP1Clean.Export.SpatialGapSources
import SP1Clean.Export.SpatialGapExclusion
import SP1Clean.Export.SpatialExecutionFacts
import SP1Clean.Export.SpatialReadProjection
import SP1Clean.Export.WriteQuietReplay
import SP1Clean.Proofs.Completeness.WriteBufferFootprint
import SP1Clean.Export.WritePacketReadCapacity
import SP1Clean.Proofs.Completeness.WriteProbeBatchLedger
import SP1Clean.Export.FixedImageCapacity
import SP1Clean.Export.FixedHintCapacity
import SP1Clean.Proofs.Completeness.HintReadLedger
import SP1Clean.Proofs.Completeness.HintReadCapacity
import SP1Clean.Export.InstalledHintCompleteness
import SP1Clean.Proofs.Completeness.ObservationCapacity
import SP1Clean.Proofs.Completeness.HintInventory
import SP1Clean.Proofs.Chips.HostControlPopulate
import SP1Clean.Proofs.Completeness.ObservationData
import SP1Clean.Proofs.Completeness.MixedInstructionTables
import SP1Clean.Proofs.Completeness.MixedSyscallRows
import SP1Clean.Proofs.Completeness.WriteObservationCuts
import SP1Clean.Export.CompiledOrdinaryPreset

/-! # Compiled native capstone contract audit

These examples pin the generic interface by spelling out acceptance and the complete-state
interpretation. The native installation supplies the soundness proof and compiler separately.
The command writes a dependency manifest to `CAPSTONE_SURFACE_OUT`: declaration types and
definition bodies are followed, but theorem proof bodies are not. External declarations form
the boundary supplied by the immutable dependency pins. Structural fingerprints detect drift;
they are not cryptographic commitments or a substitute for reviewing the definitions.

Run through `scripts/check_capstone_contract.py`, which builds the dependency first, checks
completion and diagnostics, and diffs the manifest. No main-library declaration is introduced.
-/

open Clean

open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.FormalModel.Shard
  SP1Clean.Soundness.Shard Air.Flat

section Contract

variable {p : ℕ} [Fact p.Prime]
variable (ensemble : Ensemble (ZMod p) SP1PublicIO) (limits : ResourceLimits)
  (commitments : CommitmentStatement) (image : ProgramImage) (source target : ExecutionSnapshot) (header : SP1PublicIO (ZMod p))

example (heights : List ℕ) : ensemble.Statement Balance.logUp header heights ↔
    ensemble.interactionsFit Balance.logUp heights ∧
    ∃ witness : EnsembleWitness ensemble,
      witness.publicInput = header ∧ witness.heights = heights ∧
        witness.Constraints ∧ witness.Balanced Balance.logUp := Iff.rfl

example : SoundnessTarget ensemble limits commitments image source target =
    (∀ publicInput heights, True → ensemble.Statement Balance.logUp publicInput heights →
      ∃ events, (sp1Machine p image).Trace source.realize events target.realize ∧
        publicInput = SP1StateBoundary.ofExecution source target commitments ∧ ExecutionSourceValid image source ∧
        nativeProfile limits p image source target events ∧
        ExecutionPath.ReleaseLinks (policy p image) image.program source.realize events ∧
        commitments.WellFormed p ∧ commitments.Matches events) := rfl

example : CompilerTarget ensemble limits commitments image source target =
    EnsembleCompiler ensemble Balance.logUp (List ExecutionEvent)
      (fun publicInput events => (sp1Machine p image).Trace source.realize events target.realize ∧
        publicInput = SP1StateBoundary.ofExecution source target commitments ∧ ExecutionSourceValid image source ∧
        nativeProfile limits p image source target events ∧
        ExecutionPath.ReleaseLinks (policy p image) image.program source.realize events ∧
        commitments.WellFormed p ∧ commitments.Matches events) := rfl

-- Together the targets are exactly a realization of the SP1 machine.
example (sound : SoundnessTarget ensemble limits commitments image source target)
    (compiler : CompilerTarget ensemble limits commitments image source target) :
    Realizes (sp1Machine p image) ensemble Balance.logUp (boundary source target)
      (admissible limits commitments image source target) :=
  ⟨sound, compiler⟩

example (realization : Realizes (sp1Machine p image) ensemble Balance.logUp (boundary source target)
    (admissible limits commitments image source target)) :
    (∃ heights, ensemble.Statement Balance.logUp (SP1StateBoundary.ofExecution source target commitments) heights) ↔ ∃ events, ReleaseStatementExecution limits p commitments image source target events :=
  SP1Clean.Soundness.Shard.statement_iff realization

end Contract

section NativeTraceContract

open SP1Clean.Soundness SP1Clean.Channels SP1Clean.Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]
variable {image : ProgramImage} {source target : ExecutionSnapshot}
  {final : HostHintQueue.State (ZMod p)}
  {commitments : CommitmentStatement} {header : SP1PublicIO (ZMod p)}

-- Pin the headline theorem's application surface independently of its proof.
attribute [local irreducible] HostObserved.ensemble
example (fresh : (CommitmentDeclaration.source (p := p) commitments).circuit.name ∉
      (installed image source target final).tables.map (·.circuit.name))
    (registered : CommitmentDeclaration.channel.toRaw ∈
      (installed image source target final).channels)
    (heights : List ℕ)
    (accepted : (CommitmentEnsemble.install commitments
      (installed image source target final) fresh registered).Statement .logUp header heights) :
    SailTrace commitments image source target final header :=
  sail_trace accepted

example :
    SailTrace commitments image source target final header ↔
      ExecutionSourceValid image source ∧ header.SourceFor source ∧ SailBoundary.Spec source target header ∧
        CommitmentBoundary.Spec commitments header ∧
        ∃ (events : List ExecutionEvent) (actual : ExecutionState),
          (sp1Machine p image).Trace source.realize events actual ∧
          commitments.Matches events ∧
          (∀ event ∈ events, HostReceiptProfile.event true event) ∧
          ExecutionPath.Encoded (SP1Clean.FormalModel.Shard.policy p image) image.program source.realize events ∧
          ExecutionPath.ReleaseLinks (SP1Clean.FormalModel.Shard.policy p image) image.program source.realize events ∧
          SP1Clean.FormalModel.Shard.DynamicMatch source target events ∧ Endpoint source target final header events actual := Iff.rfl

-- These are complete boundary maps, not just values at accessed addresses.
example {events : List ExecutionEvent} {actual : ExecutionState}
    (endpoint : Endpoint source target final header events actual) :
    actual.sail.mem = target.sail.memorySnapshot.memory.toSailMemory (2 ^ 48) ∧
      (∀ index, actual.sail.get_reg? index = some (target.sail.memorySnapshot.read (.reg index))) ∧
      actual.clock = StateMsg.timeNat (finalBoundaryStateMessage header) :=
  ⟨endpoint.ram, endpoint.registers, endpoint.clock⟩

end NativeTraceContract

namespace CapstoneContractAudit

open Lean

private def assemblyRoots : Array Name := #[
  ``SP1Clean.FormalModel.StockPublicOutput.acceptsCore,
  ``SP1Clean.FormalModel.StockPublicOutput.commitment_projection,
  ``SP1Clean.Soundness.Shard.statement_iff,
  ``SP1Clean.Soundness.Shard.SoundnessTarget,
  ``SP1Clean.Soundness.Shard.CompilerTarget,
  ``SP1Clean.Soundness.Shard.SailTrace,
  ``SP1Clean.Soundness.Shard.Endpoint,
  ``SP1Clean.Soundness.Shard.sail_trace,
  ``SP1Clean.Export.InstalledAssembly.proverStatement_iff,
  ``SP1Clean.Export.InstalledAssembly.statement_iff_fixedCursor,
  ``SP1Clean.Export.InstalledAssembly.trace_of_statement,
  ``SP1Clean.Export.InstalledAssembly.execution_of_statement,
  ``SP1Clean.Export.InstalledAssembly.header_of_statement,
  ``SP1Clean.Export.InstalledAssembly.native_short_soundnessTarget,
  ``SP1Clean.Export.InstalledAssembly.native_resources_of_statement,
  ``SP1Clean.Export.InstalledAssembly.release_statement_iff_of_statement,
  ``SP1Clean.Export.InstalledAssembly.native_release_statement_iff_peak,
  ``SP1Clean.Export.InstalledAssembly.native_release_of_short_statement,
  ``SP1Clean.Export.InstalledAssembly.native_release_of_short_halt,
  ``SP1Clean.Export.InstalledAssembly.AcceptedChain.short_release,
  ``SP1Clean.Export.InstalledAssembly.soundness,
  ``SP1Clean.Export.InstalledAssembly.AcceptedChain.soundness,
  ``SP1Clean.Export.InstalledAssembly.AcceptedChain.boot_to_halt,
  ``SP1Clean.TraceGen.statementExecution_headerChecks,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_base_fits,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_capacity,
  ``SP1Clean.Export.InstalledAssembly.interactionsFit_grow_iff,
  ``SP1Clean.HostCallChip.main_host_interactions,
  ``SP1Clean.HostCallChip.main_other_interactions,
  ``SP1Clean.Soundness.HostLocalCore.memoryInterior_eq,
  ``SP1Clean.Soundness.HostLocalCore.localWitness_interactions,
  ``Air.Flat.TableExtension.ledger,
  ``SP1Clean.Soundness.HostLocalCore.coreExtension,
  ``SP1Clean.Semantics.ExecutionPath.reachableIn,
  ``SP1Clean.Semantics.executionSystem.exists_path,
  ``SP1Clean.TraceGen.WriteObservations.read?_eq_some_iff,
  ``SP1Clean.TraceGen.WriteObservations.of_admissibleExecution,
  ``SP1Clean.TraceGen.WriteObservations.packets_at,
  ``SP1Clean.Export.WriteObservationAssembly.statement_iff,
  ``SP1Clean.Export.WriteObservationAssembly.table_count,
  ``SP1Clean.Export.WriteObservationAssembly.queue_slots,
  ``SP1Clean.Semantics.HintQueue.node?_prepend_at,
  ``SP1Clean.Export.WriteObservationAssembly.allocation_slots,
  ``SP1Clean.Export.WriteObservationAssembly.allocation_word_slots,
  ``SP1Clean.WriteAllocation.open_ledger,
  ``SP1Clean.WriteAllocation.step_ledger,
  ``SP1Clean.WriteAllocation.Batch.openRow_valid,
  ``SP1Clean.WriteAllocation.Batch.steps_at,
  ``SP1Clean.WriteAllocation.native_allocation_ticket_at,
  ``SP1Clean.WriteAllocation.native_store_at,
  ``SP1Clean.WriteAllocation.Batch.publishes_prepend,
  ``SP1Clean.WriteAllocation.Words.populate_word,
  ``SP1Clean.WriteAllocation.Words.walk_words,
  ``SP1Clean.WriteAllocation.Words.populate_hook_available,
  ``SP1Clean.WriteAllocation.Words.populate_direct_group,
  ``SP1Clean.WriteAllocation.Words.walk_table_valid,
  ``SP1Clean.WriteAllocation.Words.word_supply,
  ``SP1Clean.WriteAllocation.Words.guarded_word_valid,
  ``SP1Clean.WriteEffects.Witness.native_collect,
  ``SP1Clean.WriteEffects.Witness.native_position,
  ``SP1Clean.WriteEffects.Witness.native_inputs,
  ``SP1Clean.WriteEffects.StreamCounts.advance_correct,
  ``SP1Clean.WriteEffects.Witness.native_node_count,
  ``SP1Clean.WriteEffects.Witness.native_word_capacity,
  ``SP1Clean.WriteEffects.Witness.native_allocation_assembly,
  ``SP1Clean.WriteEffects.Witness.allocation_occurrences,
  ``SP1Clean.WriteEffects.Witness.native_private_matches,
  ``SP1Clean.Export.WriteObservationAssembly.native_installed_allocation_matches,
  ``SP1Clean.Export.WriteObservationAssembly.assembled_hint_read_origins,
  ``SP1Clean.Export.WriteObservationAssembly.assembled_hint_word_data,
  ``SP1Clean.Export.WriteObservationAssembly.outgoing_queue_read_origins,
  ``SP1Clean.Export.WriteObservationAssembly.outgoing_queue_of_allocations,
  ``SP1Clean.WriteEffects.Witness.native_block_tables,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_write_allocation,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_write_blocks_fit,
  ``SP1Clean.WriteEffects.Witness.native_block_fit_iff,
  ``SP1Clean.WriteEffects.Witness.native_six_tables,
  ``SP1Clean.WriteEffects.Witness.native_collector_effect_tables,
  ``SP1Clean.TraceGen.MixedProgramFetches.funded,
  ``SP1Clean.TraceGen.MixedProgramFetches.projected_fetch,
  ``SP1Clean.TraceGen.MixedProgramFetches.ordinary_fetch,
  ``SP1Clean.TraceGen.InstructionProgram.active_payload,
  ``SP1Clean.Export.WriteMixedSourceTables.fetcher_program_sum,
  ``SP1Clean.TraceGen.InstalledInstructionTables.table_program,
  ``SP1Clean.TraceGen.InstalledInstructionTables.active_program,
  ``SP1Clean.TraceGen.MixedSyscallTable.active_program_fetches,
  ``SP1Clean.Export.WriteMixedFixedResources.funded,
  ``SP1Clean.Export.WriteMixedFixedResources.remaining_count,
  ``SP1Clean.Export.WriteMixedFixedResources.install_valid,
  ``SP1Clean.Export.WriteObservationAssembly.installed_funded_write_allocation,
  ``SP1Clean.Export.WriteObservationAssembly.installed_effect_joins,
  ``SP1Clean.Export.WriteObservationAssembly.compiled_observation_allocation,
  ``SP1Clean.Export.WriteObservationAssembly.native_observation_allocation,
  ``SP1Clean.Export.WriteObservationAssembly.joint_publicInput,
  ``SP1Clean.Export.WriteMixedSourceTables.ofExecution_publicInput,
  ``SP1Clean.Export.NativeShard.table_count,
  ``SP1Clean.Export.NativeShard.compiled_rows]

private def accountingRoots : Array Name := #[
  -- Original 118-table endpoint and its one-HINT_READ obstruction
  ``SP1Clean.Export.NativeShard.soundness,
  ``SP1Clean.Export.NativeShard.endpoint_statement_events,
  ``SP1CleanTest.Alignment.EventBudget.one_event_requires_count_check,
  -- Event-bounded 119-table public verifier and its canonical mixed compiler
  ``SP1Clean.Export.NativeShard.withEventCounter_table_count,
  ``SP1Clean.Export.NativeShard.withEventCounter_soundness,
  ``SP1Clean.Export.NativeShard.ExecutionFacts.counted_release_iff,
  -- Same-witness byte measurement and the separate cumulative-accounting protocol
  ``SP1Clean.Export.NativeShard.eventWitness_soundness,
  ``SP1Clean.Export.NativeShard.ExecutionFacts.stream_peaks,
  ``SP1Clean.Export.NativeShard.withEventCounter_readBytes,
  ``SP1CleanTest.Alignment.ReadBudget.one_read_requires_count_check,
  ``SP1Clean.Export.WriteObservationAssembly.physicalReadBytes_capacity,
  ``SP1Clean.Export.WriteObservationAssembly.readAccounts_iff,
  ``SP1Clean.CumulativeBudget.signed_iff,
  ``SP1Clean.CumulativeBudget.circuit,
  ``SP1Clean.CumulativeBudget.accounts_of_signed,
  ``SP1CleanTest.Alignment.ReadBudget.accumulator_crosses_characteristic,
  ``SP1Clean.Export.NativeShard.fundedWitness_event_weight,
  ``SP1Clean.Export.NativeShard.compiled_event_rows,
  ``SP1Clean.Export.NativeShard.fundedWitness_event_statement,
  ``SP1CleanTest.Alignment.EventBudget.counted_verifier_rejects_zero,
  ``SP1CleanTest.Alignment.EventBudget.physical_hint_counter,
  ``SP1Clean.Export.NativeShard.fundedWitness_byte,
  ``SP1Clean.Export.NativeShard.fundedWitness_declarations,
  ``SP1Clean.Export.WriteObservationAssembly.installed_declaration_lanes,
  ``SP1Clean.Export.NativeShard.no_statement_at_funded_heights,
  ``SP1Clean.Export.WriteSparseByteCapacity.ram_widths,
  ``SP1Clean.Export.WriteFundedByteProviders.full,
  ``SP1Clean.Export.WriteGeneratedByteClients.demand_eq,
  ``SP1Clean.Export.WriteObservationAssembly.observerByteSites_le_budget,
  ``SP1Clean.Export.WriteObservationAssembly.compiled_observer_byte_count,
  ``SP1Clean.Export.WriteObservationAssembly.observer_allocation_count,
  ``SP1Clean.Export.NativeShard.statement_iff_of_execution,
  ``SP1Clean.Export.CommitmentReaders.provider_checked,
  ``SP1Clean.Export.CommitmentReaders.physical_checked,
  ``SP1Clean.Export.NativeShard.statementWitness_other,
  ``SP1Clean.Export.NativeShard.statementWitness_constraints,
  ``SP1Clean.Export.WriteObservationAssembly.installed_observer_rows,
  ``SP1Clean.Export.WriteObservationAssembly.generated_byte_readers,
  ``SP1Clean.Export.WriteObservationAssembly.observer_byte_count,
  ``SP1Clean.Export.WriteByteLedger.funded,
  ``SP1Clean.Export.WriteByteProviderInstallation.remaining_valid,
  ``SP1Clean.Export.WriteByteConsumers.ordinary,
  ``SP1Clean.Export.WritePublicByteDemand.supervisor_readers,
  ``SP1Clean.Soundness.byteRowSpec_iff_servable,
  ``SP1Clean.Export.WriteMixedControlTables.remaining_count,
  ``SP1Clean.Export.WriteMixedControlTables.remaining_positions,
  ``SP1Clean.Export.WriteObservationAssembly.installed_control_receipts,
  ``SP1Clean.Export.WriteObservationAssembly.installed_host_exit,
  ``SP1Clean.Export.WriteObservationAssembly.installed_control_ledgers,
  ``SP1Clean.Export.WriteMixedExitLedger.public_checked,
  ``SP1Clean.TraceGen.ControlHandlers.halt_length,
  ``SP1Clean.TraceGen.ControlHandlers.raw_heights,
  ``SP1Clean.TraceGen.ControlHandlers.tables_checked,
  ``SP1Clean.TraceGen.ControlHandlers.host_matches,
  ``SP1Clean.TraceGen.ControlHandlers.terminal_closed,
  ``SP1Clean.TraceGen.HintHandlerPadding.installed_three_calls,
  ``SP1Clean.TraceGen.HintHandlerPadding.read_zero_rejected,
  ``SP1Clean.TraceGen.HintHandlerPadding.length_zero_rejected,
  ``SP1Clean.TraceGen.HintHandlers.tables_checked,
  ``SP1Clean.TraceGen.HintHandlers.transfer_matches,
  ``SP1Clean.Export.InstalledAssembly.native_immutable_queue,
  ``SP1Clean.Export.WriteObservationAssembly.installed_immutable_ledgers,
  ``SP1Clean.Export.WriteObservationAssembly.native_realized_write_tape,
  ``SP1Clean.Export.InstalledAssembly.compiled_outgoing_snapshot,
  ``SP1Clean.WriteEffects.Witness.native_slice_table,
  ``SP1Clean.Export.WriteObservationAssembly.installed_endpoint_ledgers,
  ``SP1Clean.TraceGen.HintQueueReaders.finalCursor_done,
  ``SP1Clean.TraceGen.HintQueueReaders.native_fixed_readers,
  ``SP1Clean.TraceGen.HintQueueReaders.native_funded_allocations,
  ``SP1Clean.Export.WriteObservationAssembly.native_block_origin,
  ``SP1Clean.Export.WriteObservationAssembly.native_direct_group,
  ``SP1Clean.Export.WriteObservationAssembly.native_returned_bytes,
  ``SP1Clean.Export.WriteObservationAssembly.native_placement_block,
  ``SP1Clean.Export.WriteObservationAssembly.native_guest_lane,
  ``SP1Clean.Export.WriteObservationAssembly.native_public_group_lane,
  ``SP1Clean.Export.WriteObservationAssembly.native_returned_buffer,
  ``SP1Clean.Export.WriteObservationAssembly.native_hook_batch,
  ``SP1Clean.WriteEffects.closeTable_valid,
  ``SP1Clean.Export.WriteObservationAssembly.native_allocation_walks]

private def constructionRoots : Array Name := #[
  ``SP1Clean.Export.WriteObservationAssembly.native_ordered_queue,
  ``SP1Clean.Export.WriteObservationAssembly.native_allocation_frontier,
  ``SP1Clean.Export.WriteObservationAssembly.native_allocation_word_walks,
  ``SP1Clean.Export.WriteObservationAssembly.native_persistent_queue_unique,
  ``SP1Clean.Export.WriteObservationAssembly.withCursors_ledger,
  ``SP1Clean.Export.WriteObservationAssembly.effect_lookupFree,
  ``SP1Clean.WriteEffects.groups_of_admissibleExecution,
  ``SP1Clean.WriteEffects.placement_occurrences,
  ``SP1Clean.WriteEffects.admissible_placement_heights,
  ``SP1Clean.WriteEffects.admissible_fixed_heights,
  ``SP1Clean.WriteEffects.Group.populate_valid,
  ``SP1Clean.WriteEffects.Group.populate_match_iff,
  ``SP1Clean.WriteEffects.block_authenticates,
  ``SP1Clean.WriteEffects.metadata_available,
  ``SP1Clean.WriteEffects.group_ledger,
  ``SP1Clean.Export.WriteObservationAssembly.statement_iff_of_execution,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_stream_height,
  ``SP1Clean.Export.InstalledAssembly.admissible_hint_snapshot_tables,
  ``SP1Clean.Export.InstalledAssembly.hint_snapshot_occurrences,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_hint_snapshot_height,
  ``SP1Clean.HostHintSnapshot.tableFor_closed,
  ``SP1Clean.HostHintSnapshot.Seal.tableFor_ledger,
  ``SP1Clean.Export.WriteObservationAssembly.assembled_read_origin,
  ``SP1Clean.Export.WriteObservationAssembly.assembled_hint_word_bytes,
  ``SP1Clean.Export.WriteObservationAssembly.counted_packet_tables,
  ``SP1Clean.Export.WriteSourceRegistry.physical_cut_values,
  ``SP1Clean.Export.WriteObservationAssembly.native_hint_walk,
  ``SP1Clean.Export.WriteObservationAssembly.outgoing_queue_of_immutable_reads,
  ``SP1Clean.WriteEffects.native_destination_groups,
  ``SP1Clean.Export.WriteSourceRegistry.routable_physical_cuts,
  ``SP1Clean.Export.WriteBoundaryBuild.build_sparse_covers,
  ``SP1Clean.Export.WriteBoundaryBuild.compiled_sparse_read,
  ``SP1Clean.Export.WriteBoundaryBuild.sources_of_admissibleExecution,
  ``SP1Clean.TraceGen.MixedMemoryHistory.record_chronology,
  ``SP1Clean.TraceGen.MixedMemoryHistory.heldAt_cut,
  ``SP1Clean.Export.WriteBoundaryBuild.readDemand_heldAt,
  ``SP1Clean.Export.WriteBoundaryBuild.compiled_read_source,
  ``SP1Clean.Export.WriteSourceRegistry.generated_ordinary,
  ``SP1Clean.Export.WriteSourceRegistry.classify_predecessor,
  ``SP1Clean.Export.WriteMixedSourceTables.heights,
  ``SP1Clean.Export.WriteMixedSourceTables.valid,
  ``SP1Clean.Export.WriteMixedSourceTables.ofExecution_constraints,
  ``SP1Clean.Export.WriteMixedSourceTables.read_funded,
  ``SP1Clean.Export.WriteMixedSourceTables.route_exists,
  ``SP1Clean.Export.WriteMixedSourceTables.compiledSource_valid,
  ``SP1Clean.Export.WriteMixedSourceTables.compiled_records,
  ``SP1Clean.Export.WriteMixedSourceTables.compiled_supply_fit,
  ``SP1Clean.Export.WriteMixedSourceTables.compiled_funded,
  ``SP1Clean.Export.WriteMixedSourceTables.compiled_route_exists,
  ``SP1Clean.Export.WriteMixedHostTables.remaining_count,
  ``SP1Clean.Export.WriteMixedHostTables.installed_at,
  ``SP1Clean.Export.WriteMixedHostTables.bank_state_balanced,
  ``SP1Clean.Export.WriteMixedHostTables.installed_bank_checked,
  ``SP1Clean.Export.WriteObservationAssembly.compiled_read_constraints,
  ``SP1Clean.Export.WriteObservationAssembly.compiled_read_balances,
  ``SP1Clean.TraceGen.admissibleExecution_untouched,
  ``SP1Clean.TraceGen.ordinary_plan_values,
  ``SP1Clean.TraceGen.MixedMemoryHistory.canonical,
  ``SP1Clean.TraceGen.MixedMemoryHistory.hint_tables_memory,
  ``SP1Clean.TraceGen.MixedMemoryHistory.heldAt_of_posts,
  ``SP1Clean.WriteEffects.native_dispatch_at,
  ``SP1Clean.WriteEffects.native_dispatch_table,
  ``SP1Clean.WriteEffects.native_dispatch_replay,
  ``SP1Clean.TraceGen.MixedMemoryHistory.posts_of_priors,
  ``SP1Clean.TraceGen.MixedMemoryHistory.syscall_pulls,
  ``SP1Clean.TraceGen.MixedMemoryHistory.syscall_posts,
  ``SP1Clean.TraceGen.admissibleExecution_hintSnapshot,
  ``SP1Clean.TraceGen.admissibleExecution_writePacket,
  ``SP1Clean.WriteBuffer.tables_cursor_closed,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_write_probe_bound,
  ``SP1Clean.TraceGen.releaseAdmissibleExecution_instructionBuckets,
  ``SP1Clean.TraceGen.releaseAdmissibleExecution_instructionTables,
  ``SP1Clean.TraceGen.InstalledInstructionTables.generation_padding,
  ``SP1Clean.TraceGen.InstalledInstructionTables.table_receipts,
  ``SP1Clean.TraceGen.InstalledInstructionTables.receipt_weights,
  ``SP1Clean.TraceGen.WriteObservations.installed_cuts,
  ``SP1Clean.Soundness.WriteObservationHistory.versionIntervals_effects,
  ``SP1Clean.TraceGen.WriteObservations.installed_versions,
  ``SP1Clean.TraceGen.WriteObservations.checkPacket_iff_versions,
  ``SP1Clean.TraceGen.MemoryHistoryAccess.matchingValues_of_balance,
  ``SP1Clean.TraceGen.MemoryLocationHistory.heldAt_interval,
  ``SP1Clean.TraceGen.MemoryLocationHistory.heldAt_final,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_ordinary_capacity,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_ordinary_base_fits,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_compiled_ordinary_fits,
  ``SP1Clean.Export.InstalledAssembly.observation_constructed_heights,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_observation_base_fits,
  ``SP1Clean.TraceGen.admissibleExecution_syscallPushedState,
  ``SP1Clean.TraceGen.admissibleExecution_ordinaryPushedState,
  ``SP1Clean.TraceGen.MixedBumpInput.stateBump?_eq_none_iff,
  ``SP1Clean.TraceGen.routeBumpInputs?_at,
  ``SP1Clean.TraceGen.admissibleExecution_routeMixedRows,
  ``SP1Clean.TraceGen.routeMixedRows?_at,
  ``SP1Clean.TraceGen.admissibleExecution_syscallInstruction,
  ``SP1Clean.TraceGen.admissibleExecution_syscallInputs,
  ``SP1Clean.TraceGen.syscallInstruction_stateMessages,
  ``SP1Clean.TraceGen.admissibleExecution_mixedBumpInventory,
  ``SP1Clean.Export.InstalledAssembly.bump_constructed_tables,
  ``SP1Clean.Export.InstalledAssembly.ExecutionFacts.prefix_boundary_growth,
  ``SP1Clean.Export.InstalledAssembly.fixedProvider_native_soundnessTarget,
  ``SP1Clean.Export.InstalledAssembly.native_soundnessTarget_of_boundary_budget,
  ``SP1Clean.Export.InstalledAssembly.fixedProviderPreset_bump_base_fits,
  ``SP1CleanTest.MixedStateBumpEdges.low_pc_carry_at_full_upper_limbs,
  ``SP1CleanTest.MixedStateBumpEdges.clock_carry_into_last_window,
  ``SP1CleanTest.MixedStateBumpEdges.pc_carry_into_last_top_limb,
  ``SP1CleanTest.MixedStateBumpEdges.clock_carry_past_last_window,
  ``SP1CleanTest.MixedStateBumpEdges.pc_carry_past_last_top_limb,
  ``SP1Clean.FormalModel.Shard.Executes.header_halt,
  ``SP1Clean.TraceGen.HintReadTransfers.of_admissibleExecution,
  ``SP1Clean.TraceGen.HintReadTransfers.tables_cursor_closed,
  ``SP1Clean.TraceGen.admissibleExecution_compile_from_prefix,
  ``SP1Clean.TraceGen.releaseAdmissibleExecution_compile_from_prefix,
  ``SP1Clean.TraceGen.admissibleExecution_historicalHintCapacity,
  ``SP1Clean.TraceGen.admissibleExecution_observationWitness,
  ``SP1Clean.TraceGen.admissibleExecution_observationData,
  ``SP1Clean.TraceGen.admissibleExecution_observationFits,
  ``SP1Clean.TraceGen.admissibleExecution_hintInventory,
  ``SP1Clean.HostControl.noop_spec_of_run]

private def executionRoots : Array Name := #[
  ``SP1Clean.HostNoopChip.run_of_spec,
  ``SP1Clean.HostControl.choice_spec_of_run,
  ``SP1Clean.Soundness.HostRegisteredCalls.noopTable_component,
  ``SP1Clean.Soundness.HostRegisteredCalls.receipt_heights,
  ``SP1Clean.Soundness.HostRegisteredCalls.classified,
  ``SP1Clean.Semantics.HostReceiptProfile.installed_code_iff,
  ``SP1Clean.Export.InstalledAssembly.enter_verify_slot,
  ``SP1Clean.TraceGen.routed_successor_at,
  ``SP1Clean.FormalModel.Shard.Executes.dynamicMatch,
  ``SP1Clean.Export.InstalledAssembly.executionFlag_iff_identity,
  ``SP1Clean.Export.InstalledAssembly.target_ram_changes_of_statement,
  ``SP1Clean.Semantics.ByteMemory.intervals_length_minimal,
  ``SP1Clean.Semantics.ByteMemory.intervals_congr,
  ``SP1Clean.Export.fixedProgram_occurrences,
  ``SP1Clean.Export.fixedPermission_occurrences,
  ``SP1Clean.Export.fixed_hint_occurrences,
  ``SP1Clean.FormalModel.Shard.AdmissibleExecution.fixed_hint_capacity,
  ``SP1Clean.Semantics.HintReadDemand.writeBytes,
  ``SP1Clean.TraceGen.HintReadCapacity.table_counts,
  ``SP1Clean.TraceGen.HintReadCapacity.padded_counts_le,
  ``SP1Clean.FormalModel.Shard.AdmissibleExecution.fixed_image_capacity,
  ``SP1Clean.TraceGen.QuietWordIntervals.funded_openings,
  ``SP1Clean.TraceGen.QuietWordIntervals.opening_cells,
  ``SP1Clean.TraceGen.QuietWordIntervals.sail_at_cut,
  ``SP1Clean.WriteBuffer.footprint_keys,
  ``SP1Clean.WriteProbe.QuietOpening.compiled_table,
  ``SP1Clean.WriteProbe.QuietOpening.inputs_source_funded,
  ``SP1Clean.WriteProbe.QuietOpening.PacketOpening.probe_receipts,
  ``SP1Clean.WriteProbe.QuietOpening.compiled_probes,
  ``SP1Clean.WriteProbe.QuietOpening.compiled_receipts,
  ``SP1Clean.Export.WriteQuietCapacity.compiled_private_fit,
  ``SP1Clean.WriteProbe.SparseBoundary.compiled_gaps,
  ``SP1Clean.Export.NativeShard.OrderedGaps.compiled,
  ``SP1Clean.Export.NativeShard.OrderedGaps.boundary_heights,
  ``SP1Clean.TraceGen.MixedMemoryHistory.touched_cells_le,
  ``SP1Clean.Export.NativeShard.OrderedGaps.ram_byte_reservation,
  ``SP1CleanTest.Alignment.Core.SparseWriteCapacity.zero_ram_rows_at_all_three_sites,
  ``SP1Clean.WriteBuffer.pointReads_partition,
  ``SP1Clean.WriteProbe.joint_ledgers,
  ``SP1Clean.Export.WritePacketReadCapacity.compiled,
  ``SP1Clean.WriteProbe.QuietOpening.physical_sites,
  ``SP1Clean.WordOrder.circuit,
  ``SP1Clean.MemoryRank.circuit,
  ``SP1Clean.Export.NativeShard.OrderedGaps.withSnapshots_constraints,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_byte_ledger,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_read_charges,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_witness,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_host_call_geometry,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_host_call,
  ``SP1Clean.TraceGen.MixedSyscallTable.routing_weights,
  ``SP1Clean.Export.MixedSyscallLedger.supervisor,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_syscall,
  ``SP1Clean.TraceGen.MixedSyscallTable.public_ledger,
  ``SP1Clean.TraceGen.CommitBanks.lane_public_ledger,
  ``SP1Clean.TraceGen.CommitBanks.syscall_public_payloads,
  ``SP1Clean.Export.WriteMixedHostTables.supervisor_publicValues,
  ``SP1Clean.Export.WriteMixedHostTables.historicalLedger_length,
  ``SP1Clean.Export.WriteMixedHostTables.historicalLedger_capacity,
  ``SP1Clean.Export.WriteMixedHostTables.historicalLedger_balanced,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_publicValues,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_cpu_state,
  ``SP1Clean.Export.SpatialPermissionMembership.generated,
  ``SP1Clean.Export.SpatialPermissionMembership.supervisor_ledger,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_permission_membership,
  ``SP1Clean.WriteEffects.Witness.collected_queue_ticket,
  ``SP1Clean.WriteEffects.Witness.queue_ticket_funding,
  ``SP1Clean.Export.WriteObservationAssembly.installed_queue_tickets,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_program,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_declarations,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_exit,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_buffer_effects,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_observer_funding,
  ``SP1Clean.Export.NativeShard.SpatialReads.observed_write_tape_of_statement,
  ``SP1Clean.Export.NativeShard.SpatialReads.write_execution_of_receipts,
  ``SP1Clean.Export.NativeShard.SpatialReads.execution_endpoint,
  ``SP1Clean.Export.NativeShard.SpatialReads.execution_facts,
  ``SP1Clean.Export.NativeShard.SpatialReads.carrier_event_bound,
  ``SP1Clean.Export.NativeShard.SpatialReads.physical_read_bytes_bound,
  ``SP1Clean.Export.NativeShard.SpatialReads.soundness,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.execution_write_words,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.soundness,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.remaining_resources,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.allocation_soundness,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.allocation_compiled_witness,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.remaining_peaks,
  ``SP1Clean.Semantics.HintQueue.checkOccupancies_iff,
  ``SP1Clean.Semantics.ExecutionStep.boundaryPayload_balance,
  ``SP1Clean.Export.NativeShard.SpatialReads.CompilerFunding,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.compiled_witness,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.channels_eq,
  ``SP1CleanTest.Alignment.HintWriteBudget.raw_rejects]

private def spatialMemoryRoots : Array Name := #[
  ``SP1Clean.Export.NativeShard.SpatialReads.StatementCheck.ledger_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.ExecutionBoundaryCheck.registry,
  ``SP1Clean.Export.NativeShard.SpatialReads.ExecutionBoundaryCheck.ledger_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.ExecutionBoundaryCheck.funded,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.boundary_ledger_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.boundary_funded,
  ``SP1Clean.Export.NativeShard.SpatialReads.ClosedBoundaryCheck.registry,
  ``SP1Clean.Export.NativeShard.SpatialReads.ClosedBoundaryCheck.ledger_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.ClosedBoundaryCheck.funded,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.closedBoundary_ledger_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.allocation_closedBoundary_ledger_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.streamCheck_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.streamCheck_funded,
  ``SP1Clean.Semantics.HintQueue.canonical_store_fits_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.execution_path_of_statement,
  ``SP1Clean.Export.NativeShard.SpatialReads.authentic_receipts,
  ``SP1Clean.Export.NativeShard.SpatialReads.realized_write_tape_of_statement,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_residual_byte_sites,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_observer_byte_reservation,
  ``SP1Clean.Export.NativeShard.SpatialReads.funded_byte_length_le,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_byte_readers,
  ``SP1Clean.Export.NativeShard.SpatialReads.ByteFunding.balanced,
  ``SP1Clean.Export.NativeShard.SpatialReads.ByteFunding.readers_replace,
  ``SP1Clean.Export.NativeShard.SpatialReads.instructionAndReadByteSites_after_funding,
  ``SP1Clean.Export.NativeShard.SpatialReads.projectOrdered_constraints,
  ``SP1Clean.Export.NativeShard.SpatialReads.projectOrdered_ledger,
  ``SP1Clean.Soundness.OrderedMemoryGapProviders.eraseCount_records,
  ``SP1Clean.Soundness.OrderedMemoryGapProviders.eraseCount_constraints,
  ``SP1Clean.Export.NativeShard.SpatialReads.projectNative_constraints,
  ``SP1Clean.Export.NativeShard.SpatialReads.projectNative_with_opening,
  ``SP1Clean.Export.NativeShard.SpatialReads.endpoint_of_statement,
  ``SP1Clean.TraceGen.SparseTape.replayNative?_iff,
  ``SP1Clean.TraceGen.SparseTape.replayNative?_equivalent_iff,
  ``SP1Clean.TraceGen.SparseTape.compileRows?_of_admissible,
  ``SP1Clean.TraceGen.SparseTape.instructionTables?_of_release,
  ``SP1Clean.TraceGen.HintReadTransfers.sparseInputs?_at,
  ``SP1Clean.Semantics.ExecutionStep.hostPayload_balance,
  ``SP1Clean.TraceGen.MixedMemoryHistory.batch_boundaryPayload,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.checkExecution_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_writeCursor,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_writePositions,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_ordinaryObservation,
  ``SP1Clean.Export.NativeShard.SpatialReads.FinalMemoryLedgers.compiled,
  ``SP1Clean.Export.NativeShard.SpatialReads.HintPeaks.compiled_witness,
  ``SP1Clean.Export.WriteObservationAssembly.NativeRealizedExecution.live_peaks,
  ``SP1Clean.Export.NativeShard.SpatialReads.withCumulativeResources_channelCount,
  ``SP1Clean.Export.NativeShard.SpatialReads.registered_funded,
  ``SP1Clean.Export.NativeShard.SpatialReads.HostResources.complete,
  ``SP1Clean.Export.NativeShard.SpatialReads.HintPeaks.complete,
  ``SP1Clean.Export.NativeShard.SpatialReads.HintPeaks.remaining_boundary,
  ``SP1Clean.TraceGen.SparseTape.compileBoundary?,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkExecution_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compiled_field_fit,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.soundness,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.complete,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.soundnessTarget,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compilerTarget,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.realizes,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.formalEnsemble,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.exact_execution,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.AcceptedChain.soundness,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.AcceptedChain.boot_to_halt,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.AdmittedChain.iff_compiles,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.AdmittedChain.compile_boot_to_halt,
  ``SP1Clean.TraceGen.SparseTape.split_admissible,
  ``SP1Clean.TraceGen.SparseTape.split_release,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compile_partition,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compile_partition_commitments,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compile_partition_core_execution,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.AcceptedChain.check_boot_coordinates,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkCoreOpenings_iff,
  ``SP1Clean.FormalModel.StockExecutionChain.scan_eq_some_iff,
  ``SP1Clean.FormalModel.StockExecutionChain.checkProofValues_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.nativeInventory?_of_admissible,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.stockActivity_hint_chunks,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.opensInventory_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.Compiles.submitted,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkSubmittedCore_sound,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkBootCore_sound,
  ``SP1Clean.Septic.irreducible,
  ``FiniteField.TonelliShanks.sq_of_sqrt?,
  ``FiniteField.TonelliShanks.isSome_sqrt?_iff,
  ``SP1Clean.Septic.receiveRoot?_eq_some_iff,
  ``SP1Clean.Semantics.ByteMemory.indexedWord_eq,
  ``SP1Clean.Semantics.ProgramImage.mem_loadedWordMap,
  ``SP1Clean.Semantics.ProgramImage.loadedWordMap_keys_nodup,
  ``SP1Clean.FormalModel.StockGlobalInteraction.trial?_eq_some_iff]

private def stockAndElfRoots : Array Name := #[
  ``SP1Clean.FormalModel.StockGlobalInteraction.lift?_eq_some_iff,
  ``SP1Clean.FormalModel.StockProgramSetup.initial?_perm,
  ``SP1Clean.FormalModel.StockProgramSetup.initial?_eq_some_iff,
  ``SP1Clean.FormalModel.StockGlobalInteraction.ofMemory_count,
  ``SP1Clean.FormalModel.StockGlobalInteraction.Interactions.digest?_perm,
  ``SP1Clean.FormalModel.StockGlobalInteraction.Interactions.opens_iff,
  ``SP1Clean.FormalModel.StockGlobalInteraction.Interactions.publish?_sound,
  ``SP1Clean.FormalModel.StockGlobalInteraction.Interactions.publish?_self_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.opensShardInteractions_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.publishShardInteractions?_self_iff,
  ``SP1Clean.FormalModel.StockProgramSetup.opensSetup_iff,
  ``SP1Clean.FormalModel.StockGlobalSum.start_nonsingular,
  ``SP1Clean.FormalModel.StockGlobalSum.offset_nonsingular,
  ``SP1Clean.FormalModel.StockGlobalSum.add?_eq_none,
  ``SP1Clean.FormalModel.StockGlobalSum.checkedAdd_represents,
  ``SP1Clean.FormalModel.StockGlobalSum.scan_append,
  ``SP1Clean.FormalModel.StockGlobalSum.scan_represents,
  ``SP1Clean.FormalModel.StockGlobalSum.check_iff,
  ``SP1Clean.FormalModel.StockGlobalSum.check_iff_group,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkKeyedBootCore_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkKeyedBootCore_sound,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkProgramBootCore_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkProgramBootCore_sound,
  ``SP1Clean.Semantics.Elf.mem_rom_iff,
  ``SP1Clean.Semantics.Elf.mem_image_iff,
  ``SP1Clean.Semantics.Elf.mem_zero_fill,
  ``SP1Clean.Semantics.Elf.load?_eq_some_iff,
  ``SP1Clean.Semantics.Elf.supervisor?_eq_some_iff,
  ``SP1Clean.FormalModel.ElfBootClaim.language_iff_resolve,
  ``SP1Clean.Export.ElfBoot.compile?_isSome_iff,
  ``SP1Clean.Export.ElfBoot.compile?_accepted,
  ``SP1Clean.Export.ElfBoot.language_iff,
  ``SP1Clean.Semantics.Keccak.permute_eq,
  ``SP1Clean.Soundness.KeccakDispatch.routes,
  ``SP1Clean.TraceGen.SparseTape.Supervisor.certified_compile_iff_execution,
  ``SP1Clean.Native.Keccak.Permute.raw_iff,
  ``SP1Clean.Export.BootChangePorts.Matches.ledger_iff,
  ``SP1Clean.Export.BootChangePorts.populated,
  ``CleanArkLib.Counter.compiled,
  ``CleanArkLib.Counter.language_iff,
  ``CleanArkLib.Counter.endpoints,
  ``CleanArkLib.Counter.falseStatement,
  ``CleanArkLib.Counter.perfectCompleteness,
  ``CleanArkLib.Memory.check_iff,
  ``CleanArkLib.Memory.encoded,
  ``CleanArkLib.Memory.trace_iff,
  ``CleanArkLib.CommittedTables.falseStatement,
  ``CleanArkLib.CommittedTables.perfectCompleteness,
  ``CleanArkLib.CommittedSlots.valid_iff_system,
  ``CleanArkLib.CommittedSlots.falseAcceptance_le,
  ``CleanArkLib.CommittedSlots.perfectCompleteness,
  ``CleanArkLib.TableSystem.Slots.satisfies_iff_native,
  ``CleanArkLib.TableSystem.Slots.statement_of_satisfies,
  ``CleanArkLib.TableSystem.Slots.packed_iff,
  ``CleanArkLib.TableSystem.Slots.check_iff,
  ``SP1Clean.Export.BootTables.checkAssignment_iff,
  ``SP1Clean.Export.BootTables.compileAssignment?_isSome_iff,
  ``SP1Clean.Export.BootTables.compileAssignment?_accepted,
  ``SP1Clean.Export.BootTables.slot_check_iff,
  ``SP1Clean.Export.BootTables.compiled_slots,
  ``CleanArkLib.TableSystem.Slots.language_iff,
  ``CleanArkLib.TableSystem.Slots.replace_fixed_iff,
  ``CleanArkLib.TableSystem.Slots.matches_provider,
  ``StaticTable.payload_fits_iff,
  ``StaticTable.wired_opened_iff,
  ``StaticTable.wired_iff_zero,
  ``CleanArkLib.TableSystem.Gates.exists_iff,
  ``SP1Clean.Export.BootTables.controls_iff,
  ``CleanArkLib.TableSystem.Slots.replace_external_iff,
  ``SP1Clean.FormalModel.BootClaim.BootRegisters.restore_frame,
  ``SP1Clean.FormalModel.BootClaim.BootRegisters.pc_restore,
  ``SP1Clean.FormalModel.BootClaim.TargetOpening.snapshot_realize,
  ``SP1Clean.Export.BootChangeCheck.accepts_iff,
  ``SP1Clean.Export.BootChangeCheck.release_bounds,
  ``SP1Clean.Export.BootChangeCheck.valid_iff_evaluated,
  ``SP1Clean.Export.BootChangeCheck.populated,
  ``SP1Clean.Export.BootExecution.cellCount_eq,
  ``SP1Clean.Export.BootExecution.slot_geometry_eq,
  ``SP1Clean.Export.BootExecution.compiled_slots_fit,
  ``SP1Clean.Export.BootExecution.language_iff_slots,
  ``SP1Clean.Export.BootExecution.OpenedWitness.toSlots_physical,
  ``SP1Clean.Export.BootTables.slot_satisfies_iff,
  ``SP1Clean.Export.BootTables.flags_of_constraints,
  ``SP1Clean.Export.BootTables.Declarations.block_eq,
  ``SP1Clean.Export.BootTables.Declarations.installed_iff,
  ``SP1Clean.FinalMemoryChange.read_slots,
  ``SP1Clean.Export.BootTables.Registers.matches,
  ``SP1Clean.Export.BootTables.Ram.matches,
  ``SP1Clean.Export.BootRamTarget.accepts_iff,
  ``SP1Clean.Export.BootRamCells.wired_iff_zero,
  ``SP1Clean.Export.BootRamCells.installed_iff,
  ``SP1Clean.Export.BootRamCells.withBytes_iff,
  ``SP1Clean.Export.BootRamTotals.exact_counts,
  ``SP1Clean.Export.BootRamTotals.balance,
  ``SP1Clean.Export.BootRamCharge.checked_iff,
  ``SP1Clean.Export.BootHostCheck.valid_iff,
  ``SP1Clean.Export.BootPayload.checked_iff,
  ``SP1Clean.Export.BootTotals.delta_iff]

private def bootCellsRoots : Array Name := #[
  ``SP1Clean.Export.BootRamEdges.ledger_iff,
  ``SP1Clean.Export.BootRamEdges.ports_legal,
  ``SP1Clean.Export.BootRamEdges.canonical_iff,
  ``Gadgets.TablePadding.circuit_spec,
  ``SP1Clean.Export.BootRamEdges.total_patch,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_global_sum_of_retirements,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_global_sum_of_initializers,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileGlobalMemory?_messages_of_fresh,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_global_sum_of_fresh,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_global_sum_of_no_hintRead,
  ``SP1Clean.Export.BootTables.physical_header_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.localMemoryRows?_handoff,
  ``SP1Clean.Export.BootTables.checked_changes_iff,
  ``SP1Clean.Export.BootTables.WithChanges.accepts,
  ``SP1Clean.Export.BootTables.Packed.check_iff,
  ``SP1Clean.Export.BootTables.Packed.compiled,
  ``SP1Clean.Export.BootTables.Packed.compile?_release_iff,
  ``SP1Clean.Export.BootTables.Packed.elf_executes_iff,
  ``SP1Clean.Export.BootTables.Packed.elf_satisfiable_iff,
  ``SP1Clean.FormalModel.BootClaim.EndpointData.opening_ofSnapshot,
  ``SP1Clean.FormalModel.BootClaim.EndpointData.snapshot_memory,
  ``SP1Clean.Export.BootChangeCheck.check_iff,
  ``SP1Clean.Export.BootChangeZero.iff_valid,
  ``SP1Clean.Export.BootExecution.EditWitness.memory,
  ``SP1Clean.Export.BootExecution.EditWitness.check_iff,
  ``Gadgets.ByteChunks.opened_pack,
  ``Gadgets.ByteChunks.weights_append_pack,
  ``Gadgets.ByteChunks.cuts_injective,
  ``Gadgets.ByteChunks.eval_weights,
  ``SP1Clean.Export.BootHintSpans.scan_iff,
  ``SP1Clean.Export.BootHintBalance.marked_iff,
  ``SP1Clean.Export.BootHintCuts.checked_iff,
  ``SP1Clean.Export.BootHintCuts.eval_ports,
  ``SP1Clean.Export.BootHintCuts.ports_legal,
  ``SP1Clean.Export.BootHintCuts.ports_length,
  ``SP1Clean.Export.BootHintCells.installed_iff,
  ``SP1Clean.Export.BootHintSuffix.installed_iff,
  ``SP1Clean.Export.BootTables.HintNodes.covers,
  ``SP1Clean.Export.BootExecution.releaseLayout_safe,
  ``Gadgets.ByteChunks.slots_pack,
  ``Gadgets.ByteChunks.window_bytes,
  ``Gadgets.PrefixMask.eval_pickExpr,
  ``Gadgets.PrefixMask.pick_eq_length,
  ``Air.Flat.PackedRows.messages_iff,
  ``Air.Flat.PackedRows.wiredOrder_iff,
  ``SP1Clean.Export.BootWordOrder.ordered_perm_iff,
  ``SP1Clean.Export.BootWordKey.compact_inj,
  ``SP1Clean.Export.BootWordScan.candidates_spec,
  ``SP1Clean.Export.BootWordCheck.check_iff,
  ``SP1Clean.Export.BootWordCells.ledger_fits,
  ``SP1Clean.Export.BootWordCells.installed_iff,
  ``SP1Clean.Export.BootExecution.releaseSlotBudget_hintWords,
  ``SP1Clean.Export.BootTables.HintWords.ordered_iff,
  ``SP1Clean.Export.BootTables.HintWords.covers,
  ``Air.Flat.ChunkRows.candidates_spec,
  ``Air.Flat.TableSlots.wired_iff,
  ``SP1Clean.Export.BootTables.provider_matches,
  ``SP1Clean.Export.BootSnapshotOrder.schedule_eq,
  ``SP1Clean.Export.BootSnapshotKey.compact_inj,
  ``SP1Clean.Export.BootSnapshotBank.ledger_fits,
  ``SP1Clean.Export.BootSnapshotBank.valid_iff,
  ``SP1Clean.Export.BootSnapshotCells.installed_iff,
  ``SP1Clean.Export.BootSnapshotFits.fits_iff,
  ``SP1Clean.Export.BootExecution.releaseSlotBudget_snapshot,
  ``SP1Clean.Export.BootTables.Snapshot.covers,
  ``SP1Clean.Export.BootRamSupport.support_patch,
  ``SP1Clean.Export.BootRamSupport.payloadCost_ram,
  ``SP1Clean.Export.BootRetirement.boot_static,
  ``SP1Clean.Export.BootRetirement.boot_mode,
  ``SP1Clean.Export.BootRetirement.boot_finalFor,
  ``SP1Clean.Export.BootRetirement.clock_of_checkRows,
  ``SP1Clean.Export.BootFrame.advanced_iff,
  ``SP1Clean.Export.BootFrame.expected_eq,
  ``SP1Clean.Export.BootQueueSeal.checked_iff,
  ``SP1Clean.Export.BootQueueSeal.constraints_eq,
  ``SP1Clean.Export.BootQueueSeal.ports_eq,
  ``SP1Clean.Export.BootQueueSeal.boundary_eq,
  ``SP1Clean.Export.BootWriteCursor.eval_cursorExpr,
  ``SP1Clean.Export.BootWriteTerminal.packed_eq,
  ``SP1Clean.Export.BootPayload.constraints_eq,
  ``SP1Clean.Export.BootPayload.ports_eq,
  ``SP1Clean.Export.BootSailGuard.packed_eq,
  ``SP1Clean.Export.BootStreamGuard.boundaryOK_eq,
  ``SP1Clean.Export.BootResourceGuard.checked_iff,
  ``SP1Clean.Export.BootGuards.checked_iff,
  ``SP1Clean.Export.BootGuards.values_eq,
  ``SP1Clean.Export.BootExecution.Registry.table_names,
  ``SP1Clean.Export.BootExecution.Registry.channels,
  ``SP1Clean.Export.BootExecution.Retained.table_eq,
  ``SP1Clean.Export.BootVerifier.constraints_eq,
  ``SP1Clean.Export.BootVerifier.interactions_eq,
  ``SP1Clean.Export.BootStreamCells.installed_iff,
  ``SP1Clean.Export.BootTables.Streams.covers,
  ``Air.Flat.PackedRows.ledger_iff,
  ``Air.Flat.PackedRows.eval_ports,
  ``Air.Flat.PackedRows.ledger_length,
  ``Air.Flat.PackedRows.installed_iff,
  ``SP1Clean.Export.BootBlockRows.selected_eq,
  ``SP1Clean.Export.BootBlockRows.nodup_blocks,
  ``SP1Clean.Export.BootBlockCells.installed_iff,
  ``SP1Clean.Export.BootBlockCells.ledger_fits,
  ``SP1Clean.Export.BootTables.Streams.blocks_match]

private def bootTablesRoots : Array Name := #[
  ``SP1Clean.Export.BootExecution.releaseSlotBudget_blocks,
  ``SP1Clean.Export.BootExecution.Advice.unpack,
  ``SP1Clean.Export.BootExecution.Advice.valid_iff,
  ``SP1Clean.Export.BootExecution.Advice.check_iff,
  ``SP1Clean.Export.BootExecution.compiled_advice_fits,
  ``SP1Clean.Export.BootExecution.read_controls,
  ``SP1Clean.Export.BootExecution.EditWitness.header_eq,
  ``SP1Clean.Export.BootExecution.compileEdits?_source,
  ``SP1Clean.Export.BootExecution.compileEdits?_release_iff,
  ``SP1Clean.Export.BootTables.Packed.satisfies_iff,
  ``SP1Clean.Export.BootTables.Packed.providers_iff,
  ``SP1Clean.Export.BootTables.Stable.row,
  ``SP1Clean.Export.BootTables.Terminals.charged_iff,
  ``SP1Clean.Export.BootTables.Packed.boundary_of_satisfies,
  ``SP1Clean.Export.BootTables.Packed.withTerminals_iff,
  ``SP1Clean.Export.BootTables.Packed.terminals_iff,
  ``SP1Clean.Export.BootTables.Packed.withTerminals_guards,
  ``SP1Clean.Export.BootTables.Packed.withTerminals_verifier,
  ``Operations.lookups_ofFn_nil,
  ``Gadgets.IsEqual.main_lookups,
  ``Gadgets.AssocRead.main_lookups,
  ``Gadgets.TablePadding.equations_iff,
  ``Gadgets.TablePadding.equations_spec,
  ``CleanArkLib.TableSystem.Slots.Installation.Aligned.sites,
  ``CleanArkLib.TableSystem.Slots.Installation.Aligned.count,
  ``CleanArkLib.TableSystem.Slots.Installation.Aligned.holds_iff,
  ``SP1Clean.Export.BootVerifier.filter_changes,
  ``SP1Clean.Export.BootTables.RegisterGates.circuit_local,
  ``SP1Clean.Export.BootTables.EditGates.valid_iff,
  ``SP1Clean.Export.BootTables.RamGates.valid_iff,
  ``SP1Clean.Export.BootTables.Declarations.declared_iff,
  ``SP1Clean.Export.BootTables.RowInstallation.aligned,
  ``SP1Clean.Export.BootTables.Parameters.eval_expressions,
  ``SP1Clean.Export.BootTables.Parameters.bind_eq,
  ``SP1Clean.Export.BootTables.Public.holds_iff,
  ``SP1Clean.Export.BootTables.Public.satisfies_iff,
  ``SP1Clean.Export.BootTables.Public.check_iff,
  ``SP1Clean.Export.BootTables.Public.checkAssignment_iff,
  ``SP1Clean.Export.BootTables.Public.release_iff,
  ``SP1Clean.Export.BootTables.Public.compiled,
  ``SP1Clean.Export.BootTables.Public.elf_executes_iff,
  ``SP1Clean.Export.BootTables.Public.elf_satisfiable_iff,
  ``CleanArkLib.Memory.perfectCompleteness,
  ``CleanArkLib.Memory.disclose_falseAcceptance,
  ``CleanArkLib.NeutralBalance.falseAcceptance_le,
  ``CleanArkLib.TableSystem.Slots.Installation.Plan.holds_iff,
  ``CleanArkLib.LogUp.Combined.check_honest,
  ``CleanArkLib.LogUp.Combined.falseAcceptance_le,
  ``CleanArkLib.LogUp.Combined.Proof.roundtrip,
  ``CleanArkLib.LogUp.Combined.Tape.roundtrip,
  ``SP1Clean.Export.BootTables.Parameters.capacity_eq,
  ``SP1Clean.Export.BootTables.GuardRead.satisfies_iff,
  ``SP1Clean.Export.BootTables.Auxiliary.providers_iff,
  ``SP1Clean.Export.BootTables.Channels.valid_iff,
  ``SP1Clean.Export.BootTables.Channels.degree_le,
  ``SP1Clean.Export.BootTables.Opening.equiv,
  ``SP1Clean.Export.BootTables.Opening.width_eq,
  ``SP1Clean.Export.BootTables.FieldReads.readSuffix_eq,
  ``SP1Clean.Export.BootTables.FieldReads.measured_cost,
  ``SP1Clean.Export.BootTables.FieldReads.projection_budget_iff,
  ``SP1Clean.Export.BootTables.FieldReads.release_iff,
  ``SP1Clean.Export.BootTables.Committed.compiled,
  ``SP1Clean.Export.BootTables.Committed.complete,
  ``SP1Clean.Export.BootTables.Committed.realizes,
  ``SP1Clean.Export.BootTables.Committed.perfectCompleteness,
  ``SP1Clean.Export.BootTables.Committed.falseAcceptance_le,
  ``SP1Clean.Export.BootTables.Committed.disclose_falseAcceptance,
  ``SP1Clean.Export.BootTables.BytePlan.valid_iff_system,
  ``SP1Clean.Export.BootTables.Practical.Setup.replays,
  ``SP1Clean.Export.BootTables.Practical.Setup.reference_le,
  ``SP1Clean.Export.BootTables.Practical.Setup.reference,
  ``SP1Clean.Export.BootTables.Practical.Setup.combined_of_sumcheck,
  ``SP1Clean.Export.BootTables.Practical.install?,
  ``SP1Clean.Export.BootTables.Practical.Setup.install?_eq_some_iff]

private def interactiveRoots : Array Name := #[
  ``CleanArkLib.LogUp.balanced_iff_entries,
  ``CleanArkLib.LogUp.weighted_sum_eq_zero,
  ``CleanArkLib.LogUp.logDerivSum_eq_zero,
  ``CleanArkLib.LogUp.logDerivSum_eq_zero_iff,
  ``CleanArkLib.LogUp.logDerivative_eq_zero_iff,
  ``CleanArkLib.LogUp.valid_iff_logDerivative,
  ``SP1Clean.Export.BootTables.Channels.satisfies_iff_logDerivative,
  ``CleanArkLib.LogUp.Claim.decisionOn_eq,
  ``CleanArkLib.LogUp.Play.run_le,
  ``CleanArkLib.LogUp.Play.denseRun_eq,
  ``CleanArkLib.LogUp.Combined.Proof.decisionOn_eq,
  ``CleanArkLib.LogUp.Combined.dense_perfectCompleteness,
  ``CleanArkLib.LogUp.Combined.dense_falseAcceptance_le,
  ``CleanArkLib.LogUp.Combined.dense_disclose_falseAcceptance,
  ``CleanArkLib.Extraction.knowledge,
  ``CleanArkLib.Extraction.budget_iff,
  ``CleanArkLib.Extraction.one_byte_requires_read,
  ``SP1Clean.Export.BootTables.FieldReads.output_budget_iff,
  ``SP1Clean.Export.BootTables.FieldReads.checked_output_budget_iff,
  ``Gadgets.ByteChunks.Reader.decodeChecked_eq,
  ``Gadgets.ByteChunks.Reader.decodeChecked_cost,
  ``Gadgets.ByteChunks.Reader.decodeChecked_reads,
  ``Gadgets.ByteChunks.Reader.binaryTapes_lower,
  ``Gadgets.ByteChunks.Reader.decodeChecked_binaryTapes,
  ``Gadgets.ByteChunks.Reader.canonical_budget_iff,
  ``Gadgets.ByteChunks.Reader.decodeFixed_eq,
  ``Gadgets.ByteChunks.Reader.decodeFixed_positions,
  ``Gadgets.ByteChunks.Reader.canonical_fixed_budget_iff,
  ``CleanArkLib.Extraction.checked_knowledge,
  ``CleanArkLib.Extraction.checked_budget_iff,
  ``SP1Clean.Export.BootTables.FieldReads.run_checked,
  ``SP1Clean.Export.BootTables.FieldReads.runWithCost_checked,
  ``SP1Clean.Export.BootTables.FieldReads.knowledge_checked,
  ``SP1Clean.Export.BootTables.FieldReads.knowledge,
  ``SP1Clean.Export.BootTables.FieldReads.target_iff,
  ``SP1Clean.Export.BootTables.Opening.queueCell_eq,
  ``SP1Clean.Export.BootTables.Opening.readEncoded_eq,
  ``SP1Clean.Export.BootTables.FieldReads.run_encoded,
  ``SP1Clean.Export.BootTables.FieldReads.run_checked_encoded,
  ``Gadgets.ByteChunks.Reader.reindex_budget_iff,
  ``Gadgets.ByteChunks.Reader.vector_budget_iff,
  ``SP1Clean.Export.BootTables.Opening.readEncoded_budget_iff,
  ``SP1Clean.Export.BootTables.Opening.readEncoded_canonical_budget_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.verify_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.combined_complete,
  ``SP1Clean.Export.BootTables.Practical.Setup.combined_le,
  ``SP1Clean.Export.BootTables.Practical.Setup.combined,
  ``SP1Clean.Export.BootTables.FieldReads.recovered_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.combined_extraction_le,
  ``SP1Clean.Export.BootTables.Practical.Setup.reference_above_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.combined_above_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.same_tapes,
  ``SP1Clean.Export.BootTables.Practical.Setup.measured_tapes_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.oneByte_extraction,
  ``SP1Clean.Export.BootTables.Practical.Setup.oneByte_budget_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.above_of_compiled,
  ``SP1Clean.Export.BootTables.Practical.Setup.executes_of_above,
  ``SP1Clean.Export.BootTables.Practical.Setup.combined_extraction,
  ``CleanArkLib.TableSystem.Slots.eval_externalLedger,
  ``CleanArkLib.TableSystem.satisfies_iff_native,
  ``CleanArkLib.TableSystem.compiled_satisfies,
  ``CleanArkLib.TableSystem.language_iff,
  ``SP1Clean.Export.BootTables.shard_iff,
  ``SP1Clean.Export.BootTables.satisfies_iff,
  ``SP1Clean.Export.BootTables.executes_iff,
  ``SP1Clean.Export.BootTables.elf_satisfiable_iff,
  ``SP1Clean.Export.BootTables.elf_executes_iff]

private def coreAndReleaseRoots : Array Name := #[
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkElfBootCore_sound,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkElfBootCore_authenticatedLedger,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkElfPublicCore_sound,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.elfMachineKey?_eq_some_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkElfMachineCore_sound,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.checkElfMachineCore_layout,
  ``SP1Clean.StockBasefold.symbol_eq_encoded,
  ``SP1Clean.StockBasefold.commit_authPath,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compile_partition_boot_core,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileGlobalMemory?_complete,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.piecesInventory?_opens,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_of_execution,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_openings,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_native,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_global_sum,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileElfCore?_memory_balance,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.compileGlobalMemory?_history,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.memoryEndpointsBalance_of_handoffs,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.untouched_not_mem_changed,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.memoryOrigins_perm,
  ``SP1Clean.Semantics.Elf.supervisor_memory_word,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.coreRecordFields?_commitments,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.coreRecordFields?_timestamps,
  ``SP1Clean.FormalModel.StockMemoryLedger.Inventory.split_capacity,
  ``SP1Clean.FormalModel.StockMemoryLedger.opensRecord_fields,
  ``SP1Clean.FormalModel.StockMemoryLedger.Activity.mem_keys,
  ``SP1Clean.FormalModel.StockMemoryLedger.Activity.keys_nodup,
  ``SP1Clean.FormalModel.StockMemoryLedger.Activity.initial_membership,
  ``SP1Clean.FormalModel.StockMemoryLedger.Activity.initial_keys,
  ``SP1Clean.FormalModel.StockMemoryLedger.Activity.final_keys,
  ``SP1Clean.FormalModel.StockMemoryLedger.Activity.final_membership,
  ``SP1Clean.FormalModel.StockMemoryLedger.scan_at,
  ``SP1Clean.FormalModel.StockMemoryLedger.scan_terminal,
  ``SP1Clean.FormalModel.StockMemoryLedger.scan_attach,
  ``SP1Clean.FormalModel.StockCommitmentChain.checkProofValues_iff,
  ``SP1Clean.FormalModel.StockCommitmentChain.checked_banks_at,
  ``SP1Clean.FormalModel.StockCommitmentChain.rejects_inactive,
  ``SP1Clean.SP1PublicValues.namedFields_decode,
  ``SP1Clean.SP1PublicValues.decode_encode,
  ``SP1Clean.SP1PublicValues.encode_decode,
  ``SP1Clean.FormalModel.StockExecutionChain.timestampAir_finalize,
  ``SP1Clean.TraceGen.SparseTape.memorySources?_of_release,
  ``SP1Clean.TraceGen.SparseTape.originalTables?_of_release,
  ``SP1Clean.TraceGen.SparseTape.fixedTables?_of_release,
  ``SP1Clean.Export.NativeShard.SpatialReads.fundedChannels_registered,
  ``SP1Clean.Export.NativeShard.SpatialReads.fundedChannels_length,
  ``SP1Clean.Export.NativeShard.SpatialReads.MemoryOrder.compiled,
  ``SP1Clean.Export.NativeShard.SpatialReads.SnapshotMembership.compiled,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_hostRam,
  ``SP1Clean.Export.NativeShard.SpatialReads.writeTerminal_funded,
  ``SP1Clean.Export.NativeShard.SpatialReads.fundedChannels_unique_names,
  ``SP1Clean.Export.NativeShard.SpatialReads.remainingChannels_card,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_word_read,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_gap_pull,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_no_gap_push,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_matches_source,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_version_origin,
  ``SP1Clean.Export.NativeShard.SpatialReads.replay_inputs_of_statement,
  ``SP1Clean.Export.NativeShard.SpatialReads.cpu_memory_replay,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_excludes_record,
  ``SP1Clean.Export.NativeShard.SpatialReads.opening_serves_replay,
  ``SP1Clean.Export.NativeShard.SpatialReads.quiet_reads_of_statement,
  ``SP1Clean.Soundness.ByteProviderDemand.supply_height_le,
  ``SP1Clean.Export.WriteMixedSourceTables.point_source_capacity,
  ``SP1Clean.Export.WriteMixedSourceTables.split_packet_tables,
  ``SP1Clean.Export.NativeShard.OrderedGaps.source_arrays,
  ``SP1Clean.Soundness.OrderedMemoryGapProviders.fundedTable_preserves,
  ``SP1Clean.Export.NativeShard.SpatialReads.withEventCounter_count,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled,
  ``SP1Clean.Export.WriteMixedSourceTables.instruction_reservation,
  ``SP1Clean.Export.NativeShard.SpatialReads.event_ledger,
  ``SP1Clean.Export.NativeShard.SpatialReads.whole_packet_ledgers,
  ``SP1Clean.Export.NativeShard.SpatialReads.whole_word_ledger,
  ``SP1Clean.Export.NativeShard.SpatialReads.withCumulativeResources_count,
  ``SP1Clean.Export.NativeShard.SpatialReads.read_bound,
  ``SP1Clean.Export.NativeShard.SpatialReads.whole_readback,
  ``SP1Clean.Export.NativeShard.SpatialReads.whole_gap,
  ``SP1Clean.Export.NativeShard.SpatialReads.shared_byte_lower_bound,
  ``SP1Clean.AddressSuccessor.circuit,
  ``SP1Clean.AddressSuccessor.Spec.maximal,
  ``SP1Clean.AddressSuccessor.Spec.div8_canonical,
  ``SP1Clean.WriteBuffer.word_byte_width,
  ``SP1Clean.WriteEffects.wordComponent_width,
  ``SP1Clean.WriteEffects.decoder_valid_at,
  ``SP1Clean.WriteEffects.WordOctets.circuit,
  ``SP1Clean.WriteProbe.authenticates_reads_of_versions,
  ``SP1Clean.Export.WriteObservationAssembly.RealizedMemoryReplay.quiet_version,
  ``SP1Clean.Export.NativeShard.SpatialReads.shared_byte_cost,
  ``SP1Clean.Export.NativeShard.SpatialReads.compiled_shared_byte_reservation,
  ``SP1Clean.Export.NativeShard.SpatialReads.CumulativeByteReservation.fits,
  ``SP1Clean.Export.NativeShard.SpatialReads.CumulativeByteReservation.with_hint_reads,
  ``SP1Clean.Export.NativeShard.SpatialReads.Block.Placed.instruction_ledger,
  ``SP1Clean.Export.NativeShard.SpatialReads.Block.Placed.byte_reservation,
  ``SP1Clean.Export.NativeShard.SpatialReads.HintReadRows.ledger,
  ``SP1Clean.Export.NativeShard.SpatialReads.HintReadRows.byte_reservation,
  ``SP1Clean.WriteEffects.decoder_constraints_of_inactive,
  ``SP1Clean.Export.NativeShard.withCumulativeResources_soundness,
  ``SP1Clean.Export.NativeShard.withCumulativeResources_compile,
  ``SP1Clean.Export.CumulativeInstallation.compile_statement,
  ``SP1Clean.Semantics.ExecutionPath.deterministic_of_final_clock,
  ``SP1Clean.Export.NativeShard.ExecutionFacts.readBounded_release_iff,
  ``SP1CleanTest.Alignment.ReadBudget.cumulative_rejects_zero,
  ``SP1Clean.Export.NativeShard.SpatialReads.cumulative_ledger,
  ``SP1Clean.Export.NativeShard.withCumulativeResources_table_count,
  ``SP1Clean.CumulativeBudget.additions_paid,
  ``SP1Clean.CumulativeBudget.additionTable_valid,
  ``SP1Clean.CumulativeBudget.terminal_fixed,
  ``SP1Clean.CumulativeBudget.terminalTable_valid,
  ``SP1Clean.Export.CumulativeInstallation.project_ledger,
  ``SP1Clean.Export.CumulativeInstallation.issued_ledger,
  ``SP1Clean.WriteProbe.QuietOpening.no_byte,
  ``SP1CleanTest.Alignment.Core.SparseWriteCapacity.admissible,
  ``SP1CleanTest.Alignment.Core.SparseWriteCapacity.one_quiet_opening,
  ``SP1CleanTest.Alignment.Core.SparseWriteCapacity.one_physical_opening,
  ``SP1CleanTest.Alignment.Core.SparseWriteCapacity.original_height_obstruction,
  ``SP1CleanTest.FixedRamCapacity.empty_large_ram_provider_height,
  ``SP1Clean.FormalModel.Shard.AdmissibleExecution.endpoint_ram_capacity,
  ``SP1CleanTest.FixedRamCapacity.empty_release_without_raw_statement,
  ``SP1Clean.FormalModel.Shard.Executes,
  ``SP1Clean.FormalModel.Shard.nativeProfile,
  ``SP1Clean.FormalModel.Shard.AdmissibleExecution,
  ``SP1Clean.FormalModel.Shard.ReleaseAdmissibleExecution,
  ``SP1Clean.FormalModel.Shard.ReleaseStatementExecution,
  ``SP1Clean.FormalModel.Shard.sp1Machine,
  ``Air.Flat.Realizes]

/-- Exact declarations whose types/definitions determine the audited target and machine view. -/
def roots : Array Name :=
  assemblyRoots ++ accountingRoots ++ constructionRoots ++
  executionRoots ++ spatialMemoryRoots ++ stockAndElfRoots ++
  bootCellsRoots ++ bootTablesRoots ++ interactiveRoots ++
  coreAndReleaseRoots

/-- The owning module is used rather than the namespace, which is decoupled from paths. -/
def moduleOf (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.moduleNames[index.toNat]!
  | none => env.mainModule

/-- Traverse repository definitions; pinned upstream declarations remain explicit boundary nodes. -/
def localModule (name : Name) : Bool :=
  [`SP1Clean, `SP1CleanTest, `ToClean, `SP1ToMathlib, `BootTables, `BootR1CS, `CleanArkLib].any
    (·.isPrefixOf name)

/-- Theorem bodies are kernel-checked implementation, rather than definition dependencies. -/
def body? : ConstantInfo → Option Expr
  | .thmInfo _ => none
  | info => info.value? (allowOpaque := true)

/-- Iterative traversal retains types, constructors, instances and definition bodies. -/
def manifest : CoreM Json := do
  let env ← Lean.getEnv
  let mut pending := roots.toList
  let mut seen : NameSet := {}
  let mut entries : Array (String × Json) := #[]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "missing declaration: {name}"
    let owner := moduleOf env name
    let repository := localModule owner
    let body := body? info
    entries := entries.push (name.toString, Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("local", toJson repository), ("typeFingerprint", toJson (toString (hash info.type))),
      ("bodyFingerprint", toJson (body.map (fun value => toString (hash value))))])
    if repository then
      -- A partial function has an opaque logical value. Let Lean distinguish it from
      -- ordinary recursion, whose compiler also generates a partial implementation.
      if info.isPartial || !(← Compiler.LCNF.declIsNotUnsafe name) then
        throwError s!"unsafe or partial declaration in capstone closure: {name} ({owner})"
      pending := info.type.getUsedConstants.toList ++ pending
      if let some value := body then
        pending := value.getUsedConstants.toList ++ pending
      if let .inductInfo declaration := info then
        pending := declaration.ctors ++ pending
  let sortedEntries := entries.qsort (fun left right => left.1 < right.1)
  return Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("roots", toJson (roots.map Name.toString)),
    ("declarations", Json.arr (sortedEntries.map Prod.snd))]

run_cmd do
  let some destination ← IO.getEnv "CAPSTONE_SURFACE_OUT"
    | throwError "CAPSTONE_SURFACE_OUT is required; use scripts/check_capstone_contract.py"
  let result ← Lean.Elab.Command.liftCoreM manifest
  IO.FS.writeFile destination (result.pretty ++ "\n")

end CapstoneContractAudit
