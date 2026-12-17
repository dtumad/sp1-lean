module

public import SP1Clean.Export.SpatialReadInstallation
import SP1Clean.Export.WriteInstalledReadBalances

/-! # Complete scope of the native packet read channels

The four purely internal read channels have no original supervisor sources or public
verifier traffic. The 98-table prefix and every role after the packet block are silent
on them. The appended quiet opening is an additional version publisher.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteObservationAssembly SnapshotMemoryEnsemble

/-- The private observation channels whose owners belong entirely to the WRITE block. -/
inductive Protocol where
  | headers | buffer | reads | versions

/-- The raw Clean channel at its actual field and payload type. -/
@[expose] def Protocol.channel : Protocol → RawChannel SP1Field
  | .headers => WritePacket.channel.toRaw
  | .buffer => WriteBuffer.channel.toRaw
  | .reads => readChannel.toRaw
  | .versions => versionChannel.toRaw

private theorem internal (k : Protocol) : k.channel ∈ WriteObservationAssembly.channels := by
  cases k <;> simp only [Protocol.channel,WriteObservationAssembly.channels,List.mem_cons,List.not_mem_nil,or_false] <;> tauto

variable (ctx : InstalledAssembly.Context)
private abbrev old := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target ctx.rebasedHintQueue
private abbrev obs := preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue

private theorem registered_pre (k : Protocol) : k.channel ∈ (obs ctx).channels :=
  protocol_installed _ _ _ _ _ (internal k)

/-- Every original observer protocol remains registered after installing both spatial roles. -/
theorem observer_protocol_registered (ch : RawChannel SP1Field) (member : ch ∈ WriteObservationAssembly.channels) :
    ch ∈ (assembly ctx).channels := by
  have original : ch ∈ (NativeShard.assembly ctx).channels := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (protocol_installed ctx.image ctx.source ctx.target ctx.rebasedHintQueue ch member)))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ original)

theorem registered (k : Protocol) : k.channel ∈ (assembly ctx).channels :=
  observer_protocol_registered ctx k.channel (internal k)

private theorem absent (k : Protocol) : k.channel ∉ (old ctx).channels :=
  protocol_fresh _ _ _ _ _ (internal k)

private theorem decorated_verifier (ch : RawChannel SP1Field) (off : ch ∉ (old ctx).channels) (env : Environment SP1Field) :
    (obs ctx).verifierOperations.interactionValuesWith ch env = [] := by
  change (old ctx).verifierOperations.interactionValuesWith ch env = []
  have empty : (old ctx).verifierOperations.interactionsWith ch = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a used
    change a ∈ (old ctx).verifier.operations.circuitOperations.interactions at used
    rw [Verifier.Operations.circuitOperations_interactions] at used
    have reg := (old ctx).verifier_channels (Verifier.Operations.channel_mem_of_mem_interactions used)
    have different : a.channel ≠ ch := fun h => off (h ▸ reg)
    simpa using different
  exact congrArg (List.map (AbstractInteraction.eval env)) empty

/-- The public checkers and declaration bank retain every prior verifier occurrence on channels other than the two cursor endpoints. -/
theorem public_verifier_values (ch : RawChannel SP1Field) (env : Environment SP1Field) (inPre : ch ∈ (obs ctx).channels)
    (cursor : (WriteEffects.cursorChannel (p := SP1Prime)).toRaw ≠ ch) (close : (WriteEffects.closeChannel (p := SP1Prime)).toRaw ≠ ch) :
    (OrderedGaps.assembly ctx).verifierOperations.interactionValuesWith ch env = (obs ctx).verifierOperations.interactionValuesWith ch env := by
  let declarations := NativeShard.withDeclarations ctx
  let commit := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
  let budget := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
  let host := WriteEffects.checker (p := SP1Prime) ctx.source.host ctx.target.host
  let cursors := withCursors ctx.image ctx.source ctx.target ctx.rebasedHintQueue
  have withCursor : ch ∈ cursors.channels := inPre
  have reg : ch ∈ declarations.channels := List.mem_append_left _ withCursor
  change (budget.install (commit.install declarations)).verifierOperations.interactionValuesWith _ env = _
  rw [budget.install_verifier_interactions_of_mem _ _ _ (List.mem_append_left _ reg),commit.install_verifier_interactions_of_mem _ _ _ reg]
  change (host.install cursors).verifierOperations.interactionValuesWith _ env = _
  rw [host.install_verifier_interactions_of_mem _ _ _ withCursor,withCursors_ledger]
  simp [Channel.pushedValue,Channel.pulledValue,cursor,close]

/-- None of the four private packet protocols receives any verifier interaction. -/
theorem verifier_silent (k : Protocol) (env : Environment SP1Field) :
    (OrderedGaps.assembly ctx).verifierOperations.interactionValuesWith k.channel env = [] := by
  refine (public_verifier_values ctx k.channel env (registered_pre ctx k) ?_ ?_).trans (decorated_verifier ctx k.channel (absent ctx k) env)
  all_goals apply ne_of_apply_ne RawChannel.name; cases k <;> decide

/-- Reading the 31 original publishers introduces no public boundary occurrences. -/
theorem readback_verifier_silent (env : Environment SP1Field) :
    (OrderedGaps.assembly ctx).verifierOperations.interactionValuesWith readbackChannel.toRaw env = [] := by
  refine (public_verifier_values ctx _ env WriteObservationAssembly.readback_registered ?_ ?_).trans
    (WriteSourceRegistry.verifier_silent ctx.image ctx.source ctx.target ctx.rebasedHintQueue env)
  all_goals apply ne_of_apply_ne RawChannel.name; decide

theorem readback_registered : readbackChannel.toRaw ∈ (assembly ctx).channels := by
  have earlier : readbackChannel.toRaw ∈ (obs ctx).channels := WriteObservationAssembly.readback_registered
  have upper : readbackChannel.toRaw ∈ (NativeShard.assembly ctx).channels :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ earlier))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ upper)

private theorem old_starts : (old ctx).tables.take 3 = OrderedGaps.originalComponents ctx.source.sail.memorySnapshot := by
  have eq := OrderedGaps.original_prefix ctx
  have size : 3 ≤ (old ctx).tables.length := by rw [old, WriteSourceRegistry.withSources_length]; decide
  rw [original_components, List.append_assoc, List.take_append_of_le_length size] at eq
  exact eq

private theorem prefix_silent (w : EnsembleWitness (OrderedGaps.assembly ctx))
    (ch : RawChannel SP1Field) (off : ch ∉ (old ctx).channels) (different : ch ≠ OrderedMemoryGap.channel.toRaw) :
    (w.tables.take (packetWindow ctx).start).flatMap (·.interactionsWith ch) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t member
  have listed := List.mem_map_of_mem (f := Table.component) member
  rw [source_prefix ctx w] at listed
  apply t.interactionsWith_nil_of_channel_not_mem
  intro used
  rcases List.mem_append.mp listed with gap | prior
  · obtain ⟨id, idx, provider⟩ := List.mem_map.mp gap
    rw [← provider] at used
    rcases OrderedGaps.provider_channels _ _ used with orig | eq
    · have retained : (viewFor (p := SP1Prime) ctx.source.sail.memorySnapshot id).component ∈ (old ctx).tables.take 3 := by
        rw [old_starts]; exact List.mem_map_of_mem idx
      exact off ((old ctx).tables_channels _ (List.mem_of_mem_take retained) orig)
    · exact different eq
  · exact off ((old ctx).tables_channels _ (List.mem_of_mem_drop prior) used)

/-- The original 98-table supervisor and its public verifier are silent on a newly
registered internal observer protocol distinct from the boundary cursors and gap. -/
theorem private_observer_prefix (w : EnsembleWitness (OrderedGaps.assembly ctx)) (ch : RawChannel SP1Field)
    (fresh : ch ∈ WriteObservationAssembly.channels)
    (gap : ch ≠ OrderedMemoryGap.channel.toRaw)
    (cursor : (WriteEffects.cursorChannel (p := SP1Prime)).toRaw ≠ ch)
    (close : (WriteEffects.closeChannel (p := SP1Prime)).toRaw ≠ ch) :
    w.verifierInteractionsWith ch = [] ∧ (w.tables.take (packetWindow ctx).start).flatMap (·.interactionsWith ch) = [] := by
  have off := protocol_fresh ctx.image ctx.source ctx.target ctx.rebasedHintQueue ch fresh
  constructor
  · exact (public_verifier_values ctx ch _ (protocol_installed _ _ _ _ _ fresh) cursor close).trans
      (decorated_verifier ctx ch off _)
  · exact prefix_silent ctx w ch off gap

/-- A channel absent from the retained observer roles and the declaration contributes
no traffic after the packet block, for any choice of witness arrays. -/
theorem after_packet_silent (ch : RawChannel SP1Field) (w : EnsembleWitness (OrderedGaps.assembly ctx))
    (notUsed : ch.name ∉ ((WriteObservationAssembly.tables ctx.source ctx.target ++
      [CommitmentDeclaration.source ctx.commitments]).drop (packetWindow ctx).count).flatMap
        (fun c => c.circuit.channels.map RawChannel.name)) :
    (w.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count)).flatMap (·.interactionsWith ch) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t used
  apply t.interactionsWith_nil_of_channel_not_mem
  intro included
  have member := List.mem_map_of_mem (f := Table.component) used
  rw [← List.drop_drop, List.map_drop, observer_suffix_components ctx w] at member
  exact notUsed (List.mem_flatMap.mpr ⟨t.component,member,List.mem_map_of_mem included⟩)

theorem readback_tail (w : EnsembleWitness (OrderedGaps.assembly ctx)) :
    (w.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count)).flatMap
      (·.interactionsWith readbackChannel.toRaw) = [] :=
  after_packet_silent ctx _ w (of_decide_eq_true rfl)

theorem quiet_parts (k : Protocol) (w : EnsembleWitness (OrderedGaps.assembly ctx)) :
    (w.tables.take (packetWindow ctx).start).flatMap (·.interactionsWith k.channel) = [] ∧
      (w.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count)).flatMap (·.interactionsWith k.channel) = [] := by
  exact ⟨prefix_silent ctx w k.channel (absent ctx k) (ne_of_apply_ne RawChannel.name (by cases k <;> decide)),
    after_packet_silent ctx _ w (by cases k <;> exact of_decide_eq_true rfl)⟩

end SP1Clean.Export.NativeShard.SpatialReads
