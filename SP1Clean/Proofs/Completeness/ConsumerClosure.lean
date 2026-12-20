module

public import SP1Clean.Proofs.Completeness.CanonicalClosure
public import SP1Clean.Proofs.Completeness.ChipLedger
import SP1Clean.Proofs.Completeness.CanonicalClosureWellFormed
import SP1Clean.Soundness.TypedProgram
import ToClean.Air.TableEvaluation
import ToClean.Air.VerifierChannel

/-! # Provider-free demand in the ordinary compiler

The Program projection preserves the order and multiplicities of the evaluated Clean ledger.
The instruction prefix supplies gated pulls, the public verifier is silent, and the provider
suffix contributes only a disabled Halt fetch. This leaves the signed Byte multiplicities as
the sole polarity premise for this field-generic construction.

Canonical provider balance also needs servable keys, room for the rebuilt provider rows and
the complete channel count after closure. That count includes disabled interaction sites.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open Air.Flat (Table)
open SP1Clean.Channels (programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- **Consumers only pull.** Every access the trace's consumer skeleton emits on a bus a preprocessed
provider supplies carries nonpositive multiplicity. -/
@[expose] def ConsumersOnlyPull (trace : SupportedCoreTraceWitness p) : Prop :=
  ∀ a ∈ trace.skeletonLedger,
    SupportedCoreTraceWitness.preprocessedKey (LookupAccessList.keyOf a) = true →
    LookupAccessList.multOf a ≤ 0

/-- The closure's aggregate premise, from the pointwise one. -/
theorem hnonpos_of_consumersOnlyPull (trace : SupportedCoreTraceWitness p)
    (h : ConsumersOnlyPull trace) :
    ∀ key ∈ trace.closingKeyList,
      LookupAccessList.multiplicitySum trace.skeletonLedger key ≤ 0 := by
  intro key hkey
  refine LookupAccessList.multiplicitySum_nonpos _ fun a ha hka => ?_
  exact h a ha (hka ▸ LookupAccessList.select_of_mem_closingKeys hkey)

namespace SupportedCoreTraceWitness

variable (trace : SupportedCoreTraceWitness p)

/-- Filtering the literal Clean ledgers of a table list to one ensemble channel is exactly the
erasure of the typed view of those same evaluated interactions. -/
theorem tablesCleanAccesses_filterKind_eq_typed {Message : TypeMap} [ProvableType Message]
    (tables : List (Table (ZMod p)))
    (channel : Channel (ZMod p) Message)
    (K : InteractionKind) (hkind : kindOf channel.name = K)
    (hchannel : channel.toRaw ∈ (sp1Ensemble (p := p)).channels)
    (hcomponents : ∀ table ∈ tables,
      table.component ∈ (sp1Ensemble (p := p)).tables) :
    (tablesCleanAccesses tables).filter (fun access => access.1 = K) =
      (tables.flatMap (typedTableInteractionsWith · channel)).map
        (Interaction.toAccess ∘ TypedInteraction.raw) := by
  simp only [tablesCleanAccesses, List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun table tableMem => ?_
  rw [tableCleanAccesses_filterKind table channel.toRaw K hkind
    (fun interaction interactionMem interactionKind =>
      interactions_channel_eq_of_kindOf table (hcomponents table tableMem) channel.toRaw
        hchannel interaction interactionMem
        (interactionKind.trans hkind.symm))]
  rw [← typedTableInteractionsWith_raw]
  simp only [List.map_map]

/-- The skeleton contains only physical tables from the assembled witness. -/
theorem skeletonTable_component_mem (table : Table (ZMod p))
    (tableMem : table ∈ trace.skeletonTables) :
    table.component ∈ (sp1Ensemble (p := p)).tables := by
  rw [← trace.tables_map_component]
  rw [skeletonTables, List.mem_append] at tableMem
  exact List.mem_map.mpr ⟨table,
    tableMem.elim List.mem_of_mem_take List.mem_of_mem_drop, rfl⟩

omit [Fact (2 ^ 25 < p)] in
private theorem program_silent (table : Table (ZMod p))
    (absent : programChannel.toRaw ∉ table.component.circuit.channels) :
    typedTableInteractionsWith table programChannel = [] := by
  apply List.map_eq_nil_iff.mp
  rw [typedTableInteractionsWith_raw]
  exact Table.interactionsWith_nil_of_channel_not_mem absent

/-- The ordinary constructor emits no syscall rows, so this table is silent on every channel. -/
theorem syscallInstrsInteractions_eq_nil {Message : TypeMap} [ProvableType Message]
    (channel : Channel (ZMod p) Message) :
    typedTableInteractionsWith (trace.providerTableFor .syscallInstrs) channel = [] := by
  rw [typedTableInteractionsWith,
    show (trace.providerTableFor (p := p) .syscallInstrs).table = [] from
      rfl]
  rfl

/-- The non-preprocessed provider suffix's Program interactions are exactly the halt table's
gated ECALL fetch pulls (the four Memory/State system tables are Program-silent). -/
theorem providerSuffixProgramInteractions_eq :
    (trace.providerTables.drop preprocessedProviderTableCount).flatMap
      (typedTableInteractionsWith · programChannel) =
    typedTableInteractionsWith (trace.providerTableFor .halt) programChannel := by
  have initial := program_silent (trace.providerTableFor .memoryInit) (by
    change programChannel.toRaw ∉ [Channels.memoryChannel.toRaw]
    simp [Channels.programChannel_eq_memoryChannel_false])
  have final := program_silent (trace.providerTableFor .memoryFinalize) (by
    change programChannel.toRaw ∉ [Channels.memoryChannel.toRaw]
    simp [Channels.programChannel_eq_memoryChannel_false])
  have memory := program_silent (trace.providerTableFor .memoryBump) (by
    change programChannel.toRaw ∉ [Channels.byteChannel.toRaw, Channels.memoryChannel.toRaw,
      Channels.memoryChannel.toRaw]
    simp [Channels.programChannel_eq_byteChannel_false, Channels.programChannel_eq_memoryChannel_false])
  have state := program_silent (trace.providerTableFor .stateBump) (by
    change programChannel.toRaw ∉ [Channels.byteChannel.toRaw, Channels.stateChannel.toRaw]
    simp [Channels.programChannel_eq_byteChannel_false, Channels.programChannel_eq_stateChannel_false])
  rw [providerTables_drop_preprocessed]
  simp only [List.flatMap_cons, List.flatMap_nil, initial, final, memory, state,
    trace.syscallInstrsInteractions_eq_nil, List.nil_append, List.append_nil]

/-- The actual public verifier has no Program access, independently of physical provider rows. -/
theorem verifierProgramLedger_eq_nil :
    trace.verifierLedger.filter (fun access => access.1 = InteractionKind.Program) = [] := by
  classical
  apply List.filter_eq_nil_iff.mpr
  intro access member selected
  obtain ⟨interaction, emitted, rfl⟩ := List.mem_map.mp member
  have declared : interaction.channel ∈ (sp1Ensemble (p := p)).channels := by
    obtain ⟨abstract, abstractMem, rfl⟩ := List.mem_map.mp emitted
    exact (sp1Ensemble (p := p)).verifierOperations_channels_subset
      (List.mem_map.mpr ⟨abstract, abstractMem, rfl⟩)
  have kind : kindOf interaction.channel.name = InteractionKind.Program :=
    of_decide_eq_true selected
  have same : interaction.channel = programChannel.toRaw :=
    channel_eq_of_kindOf_eq declared (by simp [sp1Ensemble_channels]) kind
  have silent := congrArg (List.map TypedInteraction.raw)
    (witness_verifierProgramInteractions_eq_nil trace.witness)
  simp only [typedInteractionValuesWith_raw, List.map_nil] at silent
  have selectedMem : interaction ∈ (sp1Ensemble (p := p)).verifierOperations.interactionValuesWith
      programChannel.toRaw (Environment.fromInput trace.witness.publicInput trace.witness.data) := by
    rw [Operations.interactionValuesWith_eq_filter, trace.witness_data]
    exact List.mem_filter.mpr ⟨emitted, by simp only [same, decide_true]⟩
  have publicEnvironment : trace.witness.data.publicEnvironment =
      Environment.fromInput trace.witness.publicInput trace.witness.data := rfl
  rw [publicEnvironment] at silent
  rw [silent] at selectedMem
  exact List.not_mem_nil selectedMem

/-- The provider-free Program ledger preserves every decoded fetch, including the Halt
padding occurrence. No row validity or channel balance is assumed. -/
theorem skeleton_program_projection :
    trace.skeletonLedger.filter (fun item => item.1 = InteractionKind.Program) =
      (decodedWitnessInstructionInteractionsWith trace.witness.data trace.witness.tables programChannel ++
        typedTableInteractionsWith (haltTable trace.witness) programChannel).map
          (Interaction.toAccess ∘ TypedInteraction.raw) := by
  have instructions :
      decodedWitnessInstructionInteractionsWith trace.witness.data trace.witness.tables programChannel =
      (trace.tables.take instructionTableCount).flatMap (typedTableInteractionsWith · programChannel) := by
    rw [decodedWitnessInstructionInteractionsWith_eq_tables trace.witness programChannel,
      trace.witness_tables]
    apply List.map_injective_iff.mpr TypedInteraction.raw_injective
    simp only [List.map_flatMap, typedTableInteractionsWith_raw]
    exact Air.Flat.withDerivedData_take_interactionsWith ..
  have halt : typedTableInteractionsWith (trace.providerTableFor .halt) programChannel =
      typedTableInteractionsWith (haltTable trace.witness) programChannel := by
    apply List.map_injective_iff.mpr TypedInteraction.raw_injective
    simp only [typedTableInteractionsWith_raw]
    exact Air.Flat.Table.interactionsWith_eq_of_rows _ _ _ trace.haltTable_witness.symm rfl
  rw [skeletonLedger, List.filter_append, trace.verifierProgramLedger_eq_nil, List.nil_append,
    tablesCleanAccesses_filterKind_eq_typed trace.skeletonTables programChannel
      InteractionKind.Program rfl (by simp [sp1Ensemble_channels]) trace.skeletonTable_component_mem,
    skeletonTables, List.flatMap_append, trace.tables_drop_preprocessed,
    trace.providerSuffixProgramInteractions_eq, halt, instructions]

/-- Each Program access is disabled or a unit pull, hence its signed multiplicity is nonpositive. -/
theorem skeleton_program_mult_nonpos (wf : trace.WellFormed) {access : LookupAccess}
    (accessMem : access ∈ trace.skeletonLedger)
    (program : (LookupAccessList.keyOf access).1 = InteractionKind.Program) :
    LookupAccessList.multOf access ≤ 0 := by
  have filtered : access ∈ trace.skeletonLedger.filter (fun item => item.1 = InteractionKind.Program) :=
    List.mem_filter.mpr ⟨accessMem, by simpa only [LookupAccessList.keyOf, decide_eq_true_eq] using program⟩
  rw [trace.skeleton_program_projection] at filtered
  obtain ⟨interaction, emitted, rfl⟩ := List.mem_map.mp filtered
  rcases List.mem_append.mp emitted with instruction | halt
  · have hp : 2 < p := by have := Fact.out (p := 2 ^ 25 < p); omega
    change signedVal (match interaction.raw.direction with
      | .push => interaction.raw.mult | .pull => - interaction.raw.mult) ≤ 0
    rcases decodedWitnessProgramInteractions_pullShape trace.witness (trace.witness_constraints wf)
        interaction instruction with disabled | pulled
    · change interaction.raw.mult = 0 at disabled
      rw [disabled]
      cases interaction.raw.direction <;> simp [signedVal]
    · rw [pulled.1, pulled.2, signedVal_neg_is_real hp (Or.inr rfl)]
      omega
  · rw [haltTable_typedProgram] at halt
    obtain ⟨row, rowMem, seen⟩ := List.mem_flatMap.mp halt
    rw [List.mem_singleton] at seen
    subst seen
    change signedVal (-(haltRow trace.witness.data row).is_real) ≤ 0
    rw [trace.haltTablePadding.2 row rowMem]
    simp [signedVal]

/-- The one residual polarity fact: only Byte accesses in the provider-free *actual Clean ledger*
need to be supplied. -/
@[expose] def ByteConsumersOnlyPull : Prop :=
  ∀ access ∈ trace.skeletonLedger,
    (LookupAccessList.keyOf access).1 = InteractionKind.Byte →
      LookupAccessList.multOf access ≤ 0

/-- `ConsumersOnlyPull` follows from generated-row well-formedness and the residual Byte-only
polarity fact; Program polarity is derived above from the 25-chip registry contract. -/
theorem consumersOnlyPull_of_byte (wf : trace.WellFormed)
    (bytePulls : trace.ByteConsumersOnlyPull) : ConsumersOnlyPull trace := by
  intro access accessMem selected
  have kind : (LookupAccessList.keyOf access).1 = InteractionKind.Byte ∨
      (LookupAccessList.keyOf access).1 = InteractionKind.Program := by
    cases kindEq : (LookupAccessList.keyOf access).1 <;>
      simp only [preprocessedKey] at selected <;> simp_all
  rcases kind with byte | program
  · exact bytePulls access accessMem byte
  · exact trace.skeleton_program_mult_nonpos wf accessMem program

/-- Program balance needs no polarity premise. The closed trace has the same consumer
ledger, so the computed fetch projection also applies to the original provider-free keys. -/
theorem canonicalClosure_program_balancedInteractions (capacity : trace.CanonicalCapacity)
    (wf : (trace.canonicalClosure capacity).WellFormed) (servable : trace.DemandServable)
    (fits : (trace.canonicalClosure capacity).channelDemand programChannel.toRaw < p) :
    BalancedInteractions ((trace.canonicalClosure capacity).witness.interactionsWith programChannel.toRaw) := by
  rw [channelDemand_eq, Air.Flat.EnsembleWitness.channelOccurrences_eq_length] at fits
  refine trace.canonicalClosure_balancedInteractions capacity wf servable programChannel.toRaw
    (by simp [sp1Ensemble_channels]) (Or.inr rfl) ?_ fits
  intro key _ program
  rw [← trace.canonicalClosure_skeletonLedger capacity]
  refine LookupAccessList.multiplicitySum_nonpos _ fun access mem same => ?_
  exact (trace.canonicalClosure capacity).skeleton_program_mult_nonpos wf mem (by rw [same]; exact program)

/-- For Byte, a pointwise polarity proof on the original consumer skeleton suffices.
The occurrence bound includes all rebuilt provider rows. -/
theorem canonicalClosure_byte_balanced_of_pulls (capacity : trace.CanonicalCapacity)
    (wf : trace.WellFormed) (servable : trace.DemandServable) (byte : trace.ByteConsumersOnlyPull)
    (fits : (trace.canonicalClosure capacity).channelDemand Channels.byteChannel.toRaw < p) :
    BalancedInteractions ((trace.canonicalClosure capacity).witness.interactionsWith Channels.byteChannel.toRaw) := by
  rw [channelDemand_eq, Air.Flat.EnsembleWitness.channelOccurrences_eq_length] at fits
  exact trace.canonicalClosure_byte_balancedInteractions capacity
    (trace.canonicalClosure_wellFormed capacity wf servable) servable
    (fun key mem _ => hnonpos_of_consumersOnlyPull trace (trace.consumersOnlyPull_of_byte wf byte) key mem) fits

end SupportedCoreTraceWitness

end SP1Clean.Soundness
