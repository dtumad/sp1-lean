import SP1Clean.Export.NativeShardBoundary
import SP1Clean.FormalModel.Contracts.OrderedMemoryGap

/-! # Locating the original Memory source slots and the fresh gap protocol

These facts identify the unchanged source snapshot providers in the complete public
shard, including its existing verifier-check channels.
-/

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Air.Flat Circuit Semantics Soundness
open SnapshotMemoryEnsemble
private abbrev F := ZMod SP1Prime
private abbrev gap := (OrderedMemoryGap.channel (p := SP1Prime)).toRaw

/-- The three original slots in source Memory order. -/
abbrev sourceIds : List TableId := [.registers,.ram,.terminal]
/-- Original register initializer, RAM initializer and order terminal. -/
abbrev originalComponents (s : MemorySnapshot) := sourceIds.map (fun id => (viewFor (p := SP1Prime) s id).component)
variable (ctx : InstalledAssembly.Context)

/-- The three final Memory components close the two published finalizers and their
fixed upper sentinel. Their component identities include the readback decorations. -/
def finalComponents : List (Component F) :=
  [WriteSourceRegistry.publisher (.finalizer false),WriteSourceRegistry.publisher (.finalizer true),
    (OrderedMemoryEnsemble.terminalView OrderedFinalProvider.channelName (by decide)).component]

/-- The first six physical slots of the complete shard use the original snapshot
providers, decorated finalizers, and their separate order terminals. -/
theorem boundary_prefix :
    (NativeShard.assembly ctx).tables.take 6 = originalComponents ctx.source.sail.memorySnapshot ++ finalComponents := by
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let base := WriteSourceRegistry.base ctx.image ctx.source ctx.target final
  let decorated := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target final
  have size : base.tables.length = 98 := WriteSourceRegistry.base_length ..
  have layout : (NativeShard.assembly ctx).tables =
      (decorated.tables ++ WriteObservationAssembly.tables ctx.source ctx.target) ++
        [CommitmentDeclaration.source ctx.commitments] := rfl
  have before : 6 ≤ decorated.tables.length := by
    rw [show decorated.tables = base.tables.mapIdx WriteSourceRegistry.decorate from WriteSourceRegistry.tables_eq ..,
      List.length_mapIdx,size]
    decide
  rw [layout,List.take_append_of_le_length (by rw [List.length_append]; omega),
    List.take_append_of_le_length before,
    show decorated.tables = base.tables.mapIdx WriteSourceRegistry.decorate from WriteSourceRegistry.tables_eq ..]
  have commute : (base.tables.mapIdx WriteSourceRegistry.decorate).take 6 =
      (base.tables.take 6).mapIdx WriteSourceRegistry.decorate := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_mapIdx,List.getElem?_take]
    by_cases h : i < 6 <;> simp [h]
  rw [commute,show base.tables.take 6 = _ from WriteSourceRegistry.boundary_prefix ..]
  simp only [WriteSourceRegistry.decorate,List.mapIdx_cons,List.mapIdx_nil]
  rfl

/-- The snapshot register, RAM and terminal sources occupy slots zero through two. -/
theorem original_prefix :
    (NativeShard.assembly ctx).tables.take 3 = originalComponents ctx.source.sail.memorySnapshot := by
  have first := congrArg (List.take 3) (boundary_prefix ctx)
  rw [List.take_take] at first
  exact first

private theorem verifier_name (stem : String) (ens : Ensemble F SP1PublicIO) :
    gap.name ≠ (VerifierChannel.channel stem ens).name := by
  intro equal
  have ending := congrArg (fun n : String => n.toList.getLast?) equal
  change (some 'p' : Option Char) = _ at ending
  change (some 'p' : Option Char) = (VerifierChannel.channelName stem ens).toList.getLast? at ending
  simp [VerifierChannel.channelName,List.replicate_succ'] at ending

/-- The new protocol has no verifier, table or registered channel in the old shard. -/
theorem fresh : gap.name ∉ (NativeShard.assembly ctx).channels.map RawChannel.name := by
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have original := WriteSourceRegistry.fresh_of_registry ctx.image ctx.source ctx.target final gap.name
    (by decide) (by
      simp only [HostLocalCore.registry,LocalCore.baseEnsemble,sp1Ensemble_channels,
        HostFinalMemory.sourceChannels,HostFinalMemory.receiptChannels,HostFinalMemory.externalChannels,
        List.map_cons,List.map_nil,List.cons_append,List.nil_append,StaticTable.channel,StaticTable.ofRows,
        MemorySnapshot.registerTable,ProgramImage.writePermissionTable,InitialMemoryLookup.membership,
        FinalRegisterValue.membership,Channel.toRaw_name]
      exact of_decide_eq_true rfl)
  simp only [NativeShard.assembly,ResourceEnsemble.install,CommitmentEnsemble.install,
    CommitmentEnsemble.withSource,NativeShard.observer,WriteObservationAssembly.native,WriteObservationAssembly.assembly,
    WriteObservationAssembly.withCursors,WriteObservationAssembly.preprocessing,PublicVerifier.install,
    ClosedVerifier.withInteractions,WriteSourceRegistry.channels_eq,List.map_append,List.map_cons,List.map_nil,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨⟨⟨⟨by decide,by decide,original⟩,verifier_name _ _⟩,verifier_name _ _⟩,verifier_name _ _⟩

end SP1Clean.Export.NativeShard.OrderedGaps
