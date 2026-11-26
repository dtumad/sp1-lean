import SP1Clean.Export.SpatialPublicChecks
import SP1Clean.Export.SpatialInstructionCapacity
import SP1Clean.Export.SpatialWholeByteCapacity

/-! # Constructing the native spatial read witness

For a release execution in the installed shard preset, the witness checks every physical
table and funds the named instruction, lookup, host, permission, read and accounting channels.
The regenerated provider bank serves the entire Byte demand within the field characteristic.
The remaining registered channels still require a whole-shard balance and occurrence proof.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard WriteProbe

private abbrev F := ZMod SP1Prime
private abbrev program := (Channels.programChannel (p := SP1Prime)).toRaw
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw

/-- The physical protocols for native read authentication, event count and cumulative read bytes. -/
def observationChannels (ctx : InstalledAssembly.Context) : List (RawChannel F) :=
  [Protocol.headers, .buffer, .reads, .versions].map Protocol.channel ++
    [(QuietOpening.source ctx.source.sail.memory).channel.toRaw, readbackChannel.toRaw, OrderedMemoryGap.channel.toRaw,
     WeightedCounter.channel F (ProgramCounterInstallation.name (assembly ctx)),
     (CumulativeBudget.chargeChannel (CumulativeInstallation.names (withEventCounter ctx))).toRaw,
     (CumulativeBudget.stateChannel (CumulativeInstallation.names (withEventCounter ctx))).toRaw]

/-- Channels for which the spatial compiler supplies the full public LogUp obligation. -/
def fundedChannels (ctx : InstalledAssembly.Context) : List (RawChannel F) :=
  StatementCheck.commitment.channel ctx :: StatementCheck.resources.channel ctx :: RetainedProtocol.all.map RetainedProtocol.channel ++
    program :: byte :: (CommitmentDeclaration.channel (p := SP1Prime)).toRaw :: Channels.exitChannel.toRaw :: HostCallChip.channel.toRaw :: Channels.syscallChannel.toRaw ::
    BufferEffect.header.channel :: BufferEffect.word.channel :: observationChannels ctx

private theorem observation_not_byte (ctx : InstalledAssembly.Context) {ch : RawChannel F}
    (listed : ch ∈ observationChannels ctx) : ch ≠ byte := by
  rcases List.mem_append.mp listed with protocol | other
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp protocol
    cases k <;> exact ne_of_apply_ne RawChannel.name (by decide)
  have distinct := CumulativeInstallation.old_distinct (withEventCounter ctx) byte
    (List.mem_cons_of_mem _ (spatial_byte_registered ctx))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl | rfl | rfl | rfl | rfl | rfl
  · apply ne_of_apply_ne RawChannel.name
    change (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name ≠ "SP1Byte"
    simp only [QuietOpening.source,ByteMemory.wordTable,StaticTable.ofRows]
    decide
  · exact ne_of_apply_ne RawChannel.name (by decide)
  · exact ne_of_apply_ne RawChannel.name (by decide)
  · exact ne_of_apply_ne RawChannel.arity (by change 0 ≠ 4; decide)
  · exact distinct.1.symm
  · exact distinct.2.symm

attribute [local irreducible] NativeShard.assembly ProgramCounterInstallation.compile CumulativeInstallation.compile

/-- A release execution constructs one witness at its canonical header. Every row satisfies
its constraints, and the funded instruction, lookup, host, permission, read and accounting channels satisfy
both LogUp obligations on that witness. The Byte count includes every physical padding site. -/
theorem compiled_witness {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = ctx.header ∧ w.Constraints ∧
      (w.interactionsWith byte).length ≤ 1500951746 ∧
      (w.interactionsWith program).length ≤ 541065217 ∧
      ∀ ch ∈ fundedChannels ctx, (Balance.logUp (F := F)).fits (w.interactionsWith ch).length ∧
        LogUpBalanced (w.interactionsWith ch) := by
  let data := ProverData.empty F
  let hint := ProverHint.empty F
  obtain ⟨mixed,route,packets,_,base,b,rows⟩ := compiled (ctx := ctx) execution preset data hint
  let typed := rows.byteReaders
  let w := accountReads base
  have transfer {ch : RawChannel F} {n : ℕ} (registered : ch ∈ (withEventCounter ctx).channels)
      (paid : CheckedLedger (base.interactionsWith ch) n) :
      (Balance.logUp (F := F)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch) := by
    rw [show w.interactionsWith ch = base.interactionsWith ch from rows.capacity.ledger ch registered]
    exact ⟨paid.fits,paid.signed⟩
  have eventReg {ch : RawChannel F} (old : ch ∈ (assembly ctx).channels) : ch ∈ (withEventCounter ctx).channels :=
    List.mem_cons_of_mem _ old
  let funded := ByteFunding.replace ctx w typed
  have reservation := Block.Placed.byte_reservation execution preset route data hint _ rows.placement rows.capacity rows.hintRows
  have byteCount := funded_byte_length_le w typed reservation rows.residualCost rows.observerCost
  have programLedger : funded.interactionsWith program = w.interactionsWith program :=
    ByteFunding.other_ledger ctx w typed _ (ne_of_apply_ne RawChannel.name (by decide))
  have programCount : (funded.interactionsWith program).length ≤ 541065217 :=
    (congrArg List.length programLedger).le.trans rows.program.1
  have header : funded.publicInput = ctx.header := (ByteFunding.header ctx w typed).trans
    ((CumulativeInstallation.compile_header _ (dispatchSlot ctx) base ctx.limits.readBytes).trans rows.header)
  refine ⟨funded,header,ByteFunding.constraints ctx w typed rows.constraints,byteCount,programCount,?_⟩
  intro ch listed
  rcases List.mem_cons.mp listed with rfl | listed
  · exact StatementCheck.funded ctx .commitment execution funded header
  rcases List.mem_cons.mp listed with rfl | listed
  · exact StatementCheck.funded ctx .resources execution funded header
  rcases List.mem_append.mp listed with retained | listed
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp retained
    rw [show funded.interactionsWith k.channel = w.interactionsWith k.channel from
      ByteFunding.other_ledger ctx w typed k.channel k.not_byte]
    exact rows.retained k
  rcases List.mem_cons.mp listed with rfl | listed
  · refine ⟨?_,Eq.mpr (congrArg LogUpBalanced programLedger) rows.program.2⟩
    simpa only [Balance.logUp,decide_eq_true_eq,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n] using
      programCount.trans_lt (show 541065217 < SP1Prime by decide)
  rcases List.mem_cons.mp listed with rfl | listed
  · refine ⟨?_,ByteFunding.balanced ctx w typed⟩
    simpa only [Balance.logUp,decide_eq_true_eq,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n] using
      byteCount.trans_lt (show 1500951746 < SP1Prime by decide)
  rcases List.mem_cons.mp listed with rfl | listed
  · dsimp only [funded]
    rw [ByteFunding.other_ledger ctx w typed _ (ne_of_apply_ne RawChannel.name (by decide))]
    exact rows.declarations
  rcases List.mem_cons.mp listed with rfl | listed
  · dsimp only [funded]
    rw [ByteFunding.other_ledger ctx w typed _ (ne_of_apply_ne RawChannel.name (by decide))]
    exact rows.exitCode
  rcases List.mem_cons.mp listed with rfl | listed
  · dsimp only [funded]
    rw [ByteFunding.other_ledger ctx w typed _ (ne_of_apply_ne RawChannel.name (by decide))]
    exact ⟨rows.hostCall.fits,rows.hostCall.signed⟩
  rcases List.mem_cons.mp listed with rfl | listed
  · dsimp only [funded]
    rw [ByteFunding.other_ledger ctx w typed _ (ne_of_apply_ne RawChannel.name (by decide))]
    exact ⟨rows.syscall.fits,rows.syscall.signed⟩
  have effect (k : BufferEffect) : (Balance.logUp (F := F)).fits (funded.interactionsWith k.channel).length ∧
      LogUpBalanced (funded.interactionsWith k.channel) := by
    dsimp only [funded]
    rw [ByteFunding.other_ledger ctx w typed k.channel (by apply ne_of_apply_ne RawChannel.name; cases k <;> decide)]
    exact ⟨(rows.bufferEffects k).fits,(rows.bufferEffects k).signed⟩
  rcases List.mem_cons.mp listed with rfl | listed
  · exact effect .header
  rcases List.mem_cons.mp listed with rfl | listed
  · exact effect .word
  rw [show funded.interactionsWith ch = w.interactionsWith ch from
    ByteFunding.other_ledger ctx w typed ch (observation_not_byte ctx listed)]
  rcases List.mem_append.mp listed with protocol | other
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp protocol
    exact transfer (eventReg (registered ctx k)) (rows.packet k)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl | rfl | rfl | rfl | rfl | rfl
  · exact transfer (eventReg List.mem_cons_self) rows.fixedWords
  · exact transfer (eventReg (readback_registered ctx)) rows.readback
  · exact transfer (eventReg (List.mem_cons_of_mem _ List.mem_cons_self)) rows.gaps
  · exact transfer List.mem_cons_self rows.retired.checked
  · exact ⟨rows.charges.charge.fits,rows.charges.charge.signed⟩
  · exact ⟨rows.charges.state.fits,rows.charges.state.signed⟩

end SP1Clean.Export.NativeShard.SpatialReads
