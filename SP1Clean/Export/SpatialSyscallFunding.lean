module

import SP1Clean.Export.MixedSyscallLedger
public import SP1Clean.Export.SpatialObserverFunding
import SP1Clean.Proofs.Completeness.MixedSyscallRouting
import ToClean.Air.TableEvaluation

/-! # Funding generic syscall routing on the spatial witness

The compiler supplies the full ordered list of physical multiplicities, including
disabled ECALL rows. Its length is the scheduler's rounded ECALL demand.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Machine Semantics Soundness TraceGen FormalModel.Shard WriteObservationAssembly WriteSourceRegistry

/-- Number of generic syscall routing sites, including the disabled suffix. -/
@[expose] def syscallSites (rows : List MixedCompiledRow) : ℕ :=
  WitnessGeneration.demandHeight (rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length

private theorem of_disabled {xs : List (Interaction SP1Field)} {n : ℕ}
    (weights : xs.map Interaction.mult = List.replicate n 0) (bound : n < SP1Prime) : CheckedLedger xs n := by
  have count := congrArg List.length weights
  simp only [List.length_map,List.length_replicate] at count
  have signed : LogUpBalanced xs := by
    intro msg
    unfold balanceOf
    apply List.sum_eq_zero
    intro v selected
    obtain ⟨site,occurs,rfl⟩ := List.mem_map.mp selected
    have zero : site.mult = 0 := List.eq_of_mem_replicate (weights ▸ List.mem_map_of_mem (List.mem_filter.mp occurs).1)
    unfold Interaction.signedMult
    split <;> simp only [zero,neg_zero]
  have fit : (Balance.logUp (F := SP1Field)).fits xs.length := by
    simpa only [Balance.logUp,decide_eq_true_eq,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n,count] using bound
  exact ⟨count,signed,fit,Balance.logUp.balancedInteractions_of_balanced _ fit signed⟩

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

include execution preset routed in
private theorem site_bound : syscallSites rows < SP1Prime := by
  obtain ⟨_,same,length⟩ := admissibleExecution_routeMixedRows execution.1.1
  cases Option.some.inj (same.symm.trans routed)
  have use := execution.1.1.work.1
  have max : ctx.limits.events ≤ 2^21 := preset.1
  have rounded : syscallSites rows ≤ 2^21 :=
    WitnessGeneration.demandHeight_le_pow ((List.length_filterMap_le ..).trans (by rw [length]; exact use.trans max))
  exact rounded.trans_lt (by decide)

/-- The generic router's signed balance and active matching obligations hold at its exact
physical height on the same spatial witness that supplies the execution and host observations. -/
theorem compiled_syscall (block added : List (Table SP1Field)) (roles extraRows) :
    let bounds := InstalledAssembly.nativeBounds preset
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    CheckedLedger (full.interactionsWith Channels.syscallChannel.toRaw) (syscallSites rows) := by
  intro bounds run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let supervisor := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  let observed := withPublicChecks (build supervisor suffix prepared.registered)
  let cpu := MixedSyscallTable.table rows data hint (WriteMixedSourceTables.heights run routed).ecall
  have seen : Channels.syscallChannel.toRaw ∈ (observer ctx).channels := List.mem_of_getElem? (i := 32) rfl
  have retained := (ecall_retained ctx).1.compiler_ledger routed data hint packets execution bounds prepared seen
    (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide)) block added roles extraRows
  have original : Channels.syscallChannel.toRaw ∈ (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
    apply (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables_channels _ (List.mem_of_getElem? (original_at ctx.image ctx.source ctx.target ctx.rebasedHintQueue (.host .ecall)))
    change Channels.syscallChannel.toRaw ∈ (HostCallLedger.producer (p := SP1Prime)).circuit.channels
    change Channels.syscallChannel.toRaw ∈ (HostCallChip.elaborated (p := SP1Prime)).channelsWithGuarantees ++ _
    rw [HostCallChip.channelsWithGuarantees_eq]
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have old : observed.interactionsWith Channels.syscallChannel.toRaw = supervisor.interactionsWith Channels.syscallChannel.toRaw :=
    public_original_ledger supervisor suffix prepared.registered Channels.syscallChannel.toRaw original (ne_of_apply_ne RawChannel.name (by decide))
      (of_decide_eq_true rfl) (by decide)
  have generated : (raw supervisor (.host .ecall)).interactionsWith Channels.syscallChannel.toRaw = cpu.interactionsWith Channels.syscallChannel.toRaw := by
    apply Table.interactionsWith_eq_of_rows
    · exact WriteMixedSourceTables.compiledSource_rows run routed data hint packets ctx.rebasedHintQueue ctx.header _ (.host .ecall)
    · rw [raw_registered]
      rfl
  have ledger : full.interactionsWith Channels.syscallChannel.toRaw = cpu.interactionsWith Channels.syscallChannel.toRaw :=
    retained.1.trans (old.trans ((MixedSyscallLedger.supervisor supervisor).trans generated))
  rw [ledger]
  exact of_disabled (MixedSyscallTable.routing_weights run.1 routed data hint _) (site_bound execution preset routed)

end SP1Clean.Export.NativeShard.SpatialReads
