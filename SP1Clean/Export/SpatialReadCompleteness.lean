import SP1Clean.Export.SpatialInstructionCapacity

/-! # Constructing the native spatial read witness

For a release execution in the installed shard preset, the witness checks every physical
table and funds ten complete channels for WRITE reads, retirement and read-byte accounting.
The remaining registered channels still require a whole-shard balance and occurrence proof.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard WriteProbe

private abbrev F := ZMod SP1Prime

/-- The physical protocols for native read authentication, event count and cumulative read bytes. -/
def observationChannels (ctx : InstalledAssembly.Context) : List (RawChannel F) :=
  [Protocol.headers, .buffer, .reads, .versions].map Protocol.channel ++
    [(QuietOpening.source ctx.source.sail.memory).channel.toRaw, readbackChannel.toRaw, OrderedMemoryGap.channel.toRaw,
     WeightedCounter.channel F (ProgramCounterInstallation.name (assembly ctx)),
     (CumulativeBudget.chargeChannel (CumulativeInstallation.names (withEventCounter ctx))).toRaw,
     (CumulativeBudget.stateChannel (CumulativeInstallation.names (withEventCounter ctx))).toRaw]

attribute [local irreducible] NativeShard.assembly ProgramCounterInstallation.compile CumulativeInstallation.compile

/-- A release execution supplies its own public witness, all row constraints and the complete
LogUp obligations on the ten observation and accounting channels. The physical Byte reservation
on instruction, RAM, HINT_READ, aligned-word and quiet-opening tables refers to this witness. -/
theorem compiled_observation_witness {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = ctx.header ∧ w.Constraints ∧
      instructionAndReadByteSites ctx w ≤ 1024983040 ∧
      ∀ ch ∈ observationChannels ctx, (Balance.logUp (F := F)).fits (w.interactionsWith ch).length ∧
        LogUpBalanced (w.interactionsWith ch) := by
  let data := ProverData.empty F
  let hint := ProverHint.empty F
  obtain ⟨mixed,route,packets,_,base,b,header,_,checked,charges,placed,_,retired,packet,fixed,readback,_,gap,hints,_,cost⟩ :=
    compiled (ctx := ctx) execution preset data hint
  let w := accountReads base
  have transfer {ch : RawChannel F} {n : ℕ} (registered : ch ∈ (withEventCounter ctx).channels)
      (paid : CheckedLedger (base.interactionsWith ch) n) :
      (Balance.logUp (F := F)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch) := by
    rw [show w.interactionsWith ch = base.interactionsWith ch from cost.ledger ch registered]
    exact ⟨paid.fits,paid.signed⟩
  have eventReg {ch : RawChannel F} (old : ch ∈ (assembly ctx).channels) : ch ∈ (withEventCounter ctx).channels :=
    List.mem_cons_of_mem _ old
  refine ⟨w,(CumulativeInstallation.compile_header _ (dispatchSlot ctx) base ctx.limits.readBytes).trans header,checked,
    Block.Placed.byte_reservation execution preset route data hint _ placed cost hints,?_⟩
  intro ch listed
  rcases List.mem_append.mp listed with protocol | other
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp protocol
    exact transfer (eventReg (registered ctx k)) (packet k)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl | rfl | rfl | rfl | rfl | rfl
  · exact transfer (eventReg List.mem_cons_self) fixed
  · exact transfer (eventReg (readback_registered ctx)) readback
  · exact transfer (eventReg (List.mem_cons_of_mem _ List.mem_cons_self)) gap
  · exact transfer List.mem_cons_self retired.checked
  · exact ⟨charges.charge.fits,charges.charge.signed⟩
  · exact ⟨charges.state.fits,charges.state.signed⟩

end SP1Clean.Export.NativeShard.SpatialReads
