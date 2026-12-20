module

public import SP1Clean.Export.WriteObservationSources
public import SP1Clean.Soundness.WriteProbeReadAuthentication
import SP1Clean.Soundness.WriteProbeConsumers
import ToClean.Air.AppendedAuthentication

/-! # Authentication of the physically installed x12 and RAM probes -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics WriteProbe WriteProbe.AccessInventory WriteSourceRegistry

variable (image : ProgramImage) (source target : ExecutionSnapshot) (final : HostHintQueue.State SP1Field)

/-- The observer receiving counted versions and furnishing host-facing probe receipts. -/
@[expose] def probeSlot : TableSlot (preprocessing image source target final).tables WriteProbe.component :=
  slot image source target final 1

attribute [local irreducible] base withSources preprocessing

private theorem silent_of_names {cs : List (Component SP1Field)} {ch : RawChannel SP1Field}
    (silent : ch.name ∉ cs.flatMap (fun c => c.circuit.channels.map RawChannel.name))
    {c : Component SP1Field} (member : c ∈ cs) : ch ∉ c.circuit.channels :=
  fun used => silent (List.mem_flatMap.mpr ⟨c, member, List.mem_map_of_mem used⟩)

private theorem version_consumers (property : Version SP1Field → Prop) (c : Component SP1Field) (member : c ∈ tables source target)
    (other : c ≠ ReadbackSupply.component) : c.Authenticates versionChannel property := by
  let rest := (tables source target).drop 2
  change c ∈ ReadbackSupply.component :: WriteProbe.component :: rest at member
  rcases List.mem_cons.mp member with installed | restEntries
  · exact (other installed).elim
  rcases List.mem_cons.mp restEntries with rfl | inTail
  · exact no_version_push property
  · apply Component.Authenticates.of_silent
    apply silent_of_names (cs := rest) _ inTail
    exact of_decide_eq_true rfl

private theorem read_consumers (property : Read SP1Field → Prop) (c : Component SP1Field) (member : c ∈ tables source target)
    (other : c ≠ WriteProbe.component) : c.Authenticates readChannel property := by
  let rest := (tables source target).drop 5
  change c ∈ ReadbackSupply.component :: WriteProbe.component :: WritePacket.component ::
    WriteBuffer.spanComponent :: WriteBuffer.wordComponent :: rest at member
  simp only [List.mem_cons] at member
  rcases member with rfl | same | rfl | rfl | rfl | inTail
  · apply Component.Authenticates.of_silent
    exact silent_of_names (cs := [ReadbackSupply.component]) (of_decide_eq_true rfl) List.mem_cons_self
  · exact (other same).elim
  · exact WritePacket.no_read_push property
  · apply Component.Authenticates.of_silent
    exact silent_of_names (cs := [WriteBuffer.spanComponent]) (of_decide_eq_true rfl) List.mem_cons_self
  · exact WriteBuffer.no_read_push property
  · apply Component.Authenticates.of_silent
    apply silent_of_names (cs := rest) _ inTail
    exact of_decide_eq_true rfl

variable {image source target final}

/-- A positive contribution from the original observer's version ledger has a genuine
timestamped physical source. This direction only needs balance of the readback channel. -/
theorem point_version_origin (w : EnsembleWitness (preprocessing image source target final))
    (checked : w.Constraints) (readback : w.BalancedChannel readbackChannel.toRaw) (i : Interaction SP1Field)
    (member : i ∈ w.interactionsWith versionChannel.toRaw) (push : i.Push) :
    ∃ v, i.msg = (toElements (M := Version) v).toArray ∧
      Meaning (rawSource ((appended image source target final).project w)) v := by
  let property := Meaning (rawSource ((appended image source target final).project w))
  exact (appended image source target final).authenticated_push w versionChannel
    (protocol_fresh image source target final _ List.mem_cons_self) (supplySlot image source target final) property
    (authenticates_versions w checked readback) (version_consumers source target property) checked i member push

/-- Send a property of each version to all the observer's physical read receipts.
Each successful probe must request a version with its complete matching payload. -/
theorem read_of_version_service (w : EnsembleWitness (preprocessing image source target final))
    (checked : w.Constraints) (property : Read SP1Field → Prop)
    (serves : ∀ v, versionChannel.pulledValue v ∈ w.interactionsWith versionChannel.toRaw → v.Serves property)
    (readsPaid : w.BalancedChannel readChannel.toRaw) (r : Read SP1Field) (requested : readChannel.pulledValue r ∈ w.interactionsWith readChannel.toRaw) :
    property r := by
  let probes := probeSlot image source target final
  have valid := authenticates_reads_of_versions (probes.table w) (probes.table_component w) (probes.table_constraints w checked)
    property (fun v emitted => serves v (probes.table_interactions_subset w _ emitted))
  exact (appended image source target final).authenticated_pull w readChannel
    (protocol_fresh image source target final _ (List.mem_cons_of_mem _ List.mem_cons_self)) probes property valid
    (read_consumers source target property) checked readsPaid r requested

/-- Every physical probe receipt exposes its authentic source word and the two original
clock endpoints bounding this exact incoming clock. -/
theorem probe_reads (w : EnsembleWitness (preprocessing image source target final))
    (checked : w.Constraints) (readback : w.BalancedChannel readbackChannel.toRaw)
    (versionsPaid : w.BalancedChannel versionChannel.toRaw) :
    ((probeSlot image source target final).table w).Authenticates readChannel
      (ReadMeaning (rawSource ((appended image source target final).project w))) := by
  let install := appended image source target final
  let probes := probeSlot image source target final
  let property := Meaning (rawSource (install.project w))
  have versions : (versionChannel (p := SP1Prime)).toRaw ∈ channels := List.mem_cons_self
  apply authenticates_reads _ _ (probes.table_component w) (probes.table_constraints w checked)
  intro version emitted
  exact install.authenticated_pull w versionChannel (protocol_fresh image source target final _ versions)
    (supplySlot image source target final) property (authenticates_versions w checked readback)
    (version_consumers source target property) checked versionsPaid
    version (probes.table_interactions_subset w _ emitted)

/-- Every actual unit read demand in the physical witness, including both the packet's
x12 length and each buffer-word request, has the original word at its requested clock. -/
theorem read_origin (w : EnsembleWitness (preprocessing image source target final))
    (checked : w.Constraints) (readback : w.BalancedChannel readbackChannel.toRaw)
    (versionsPaid : w.BalancedChannel versionChannel.toRaw) (readsPaid : w.BalancedChannel readChannel.toRaw) (read : Read SP1Field)
    (requested : readChannel.pulledValue read ∈ w.interactionsWith readChannel.toRaw) :
    ReadMeaning (rawSource ((appended image source target final).project w)) read := by
  let property := ReadMeaning (rawSource ((appended image source target final).project w))
  have reads : (readChannel (p := SP1Prime)).toRaw ∈ channels := List.mem_cons_of_mem _ List.mem_cons_self
  exact (appended image source target final).authenticated_pull w readChannel
    (protocol_fresh image source target final _ reads) (probeSlot image source target final) property
    (probe_reads w checked readback versionsPaid) (read_consumers source target property) checked
    readsPaid read requested

/-- A unit read pull physically emitted by the installed observer at a particular key, clock and word. -/
@[expose] def ReadReceipt {ens : Ensemble SP1Field SP1PublicIO} (w : EnsembleWitness ens) (r : Read SP1Field) : Prop :=
  readChannel.pulledValue r ∈ w.interactionsWith readChannel.toRaw

/-- Raw LogUp acceptance of the host stream verifier authenticates each real probe push. -/
theorem assembled_probe_reads (w : EnsembleWitness (assembly image source target final))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    ((probeSlot image source target final).table (observed w)).Authenticates readChannel
      (ReadMeaning (rawSource ((appended image source target final).project (observed w)))) :=
  probe_reads (observed w) ((observed_constraints w).mp checked)
    (observed_balance w fit raw _ readback_registered (of_decide_eq_true rfl))
    (observed_balance w fit raw _ (protocol_installed image source target final _ List.mem_cons_self) (of_decide_eq_true rfl))

/-- At the public stream checker, a requested x12 or RAM receipt identifies its original
physical source and both inclusive clocks under raw LogUp acceptance. -/
theorem assembled_read_origin (w : EnsembleWitness (assembly image source target final))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) (read : Read SP1Field)
    (requested : readChannel.pulledValue read ∈ w.interactionsWith readChannel.toRaw) :
    ReadMeaning (rawSource ((appended image source target final).project (observed w))) read := by
  have reads := protocol_installed image source target final _ (show (readChannel (p := SP1Prime)).toRaw ∈ channels
    from List.mem_cons_of_mem _ List.mem_cons_self)
  have equal := observed_ledger w readChannel.toRaw reads (of_decide_eq_true rfl)
  exact read_origin (observed w) ((observed_constraints w).mp checked)
    (observed_balance w fit raw _ readback_registered (of_decide_eq_true rfl))
    (observed_balance w fit raw _ (protocol_installed image source target final _ List.mem_cons_self) (of_decide_eq_true rfl))
    (observed_balance w fit raw _ reads (of_decide_eq_true rfl)) read (equal.symm ▸ requested)

end SP1Clean.Export.WriteObservationAssembly
