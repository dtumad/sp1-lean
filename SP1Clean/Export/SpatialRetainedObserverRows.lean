import SP1Clean.Export.SpatialReadLedgerRegistry
import SP1Clean.Export.NativeShardSourceCells
import SP1Clean.Export.OrderedSnapshotSources

/-! # Retention of the original observer rows by spatial snapshot installation

The fourteen roles after the replaced packet prefix retain their original arrays at
their registered positions. The appended immutable declaration uses its own channel.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly
private abbrev F := ZMod SP1Prime

private theorem after_fixed {n : ℕ} (after : 98 ≤ n) : SnapshotClients.roleAt n = none := by
  unfold SnapshotClients.roleAt
  cases got : WriteMixedFixedResources.indexAt n with
  | none => rfl
  | some id =>
    have size : WriteMixedFixedResources.position id < 98 := by
      cases id <;> first | decide | rename_i b; cases b <;> decide
    have same := WriteMixedFixedResources.position_of_indexAt got
    omega

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

attribute [local irreducible] OrderedGaps.assembly NativeShard.assembly SpatialReads.assembly
  OrderedGaps.withSnapshots fundedWitness WriteSourceRegistry.base WriteObservationAssembly.preprocessing

/-- Every suffix of the nineteen observation tables retains its original occurrences
through snapshot reconstruction. The appended declaration serves its own channel. -/
theorem ordered_observer_slice (skip : Nat) (bound : skip ≤ 19) (ch : RawChannel F) (outside : ch ≠ CommitmentDeclaration.channel.toRaw) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    (ordered.tables.drop (98 + skip)).flatMap (·.interactionsWith ch) = (suffix.drop skip).flatMap (·.interactionsWith ch) := by
  intro initial ordered
  have size : ordered.tables.length = 118 := ordered.same_length.symm.trans (OrderedGaps.table_count ctx)
  have length : suffix.length = 19 := (List.length_map ..).symm.trans (congrArg List.length prepared.registered)
  suffices equal : (ordered.tables.drop (98 + skip)).map (·.interactionsWith ch) = (suffix.drop skip).map (·.interactionsWith ch) ++ [[]] by
    change ((ordered.tables.drop (98 + skip)).map _).flatten = ((suffix.drop skip).map _).flatten
    rw [equal,List.flatten_append,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_drop,List.length_append,List.length_cons,List.length_nil,size,length]
    omega
  intro n left right
  have within : n < (ordered.tables.drop (98 + skip)).length := by simpa only [List.length_map] using left
  let t := (ordered.tables.drop (98 + skip))[n]
  let pos := 98 + skip + n
  let k := skip + n
  have short : n < 118 - (98 + skip) := by simpa only [List.length_drop,size] using within
  have inside : pos < ordered.tables.length := by dsimp [pos]; omega
  have actual : ordered.tables[pos]? = some t := by
    rw [List.getElem?_eq_getElem inside]
    exact congrArg some (by unfold t; rw [List.getElem_drop])
  have origin : 98 + k = pos := by dsimp [pos,k]; omega
  have role := congrArg (fun cs : List (Component F) => cs[k]?) (observer_suffix_components ctx ordered)
  simp only [List.getElem?_map,List.getElem?_drop,origin,actual,Option.map_some] at role
  rw [List.getElem_map]
  change t.interactionsWith ch = _
  by_cases old : k < 19
  · have inSuffix : k < suffix.length := length ▸ old
    let before := suffix[k]'inSuffix
    have posBefore : suffix[k]? = some before := List.getElem?_eq_getElem inSuffix
    rw [List.getElem?_append_left (show k < (tables ctx.source ctx.target).length from old),← prepared.registered,
      List.getElem?_map,posBefore,Option.map_some] at role
    have generated : (initial.tables.map Table.table)[98+k]? = some before.table := by
      unfold initial fundedWitness
      apply assembled_suffix_cells (ctx := ctx) (i := k) execution data
      rw [List.getElem?_map,posBefore,Option.map_some]
    have same := OrderedGaps.retained_arrays ctx (execution.1.1.mono bounds) routed data hint packets initial pos
      (by dsimp [pos]; omega) (after_fixed (by dsimp [pos]; omega))
    change (ordered.tables.map Table.table)[pos]? = _ at same
    rw [← origin] at same
    have cells := same.trans generated
    rw [origin,List.getElem?_map,actual,Option.map_some] at cells
    have eq := Table.interactionsWith_eq_of_rows t before ch (Option.some.inj cells) (by rw [Option.some.inj role])
    rw [List.getElem_append_left (by simp only [List.length_map,List.length_drop,length]; dsimp [k] at old; omega),
      List.getElem_map,List.getElem_drop]
    exact eq
  · have last : k = 19 := by dsimp [k] at *; omega
    rw [last,List.getElem?_append_right (show (tables ctx.source ctx.target).length ≤ 19 from le_rfl)] at role
    change some t.component = some (CommitmentDeclaration.source ctx.commitments) at role
    have silent : t.interactionsWith ch = [] := by
      apply t.interactionsWith_nil_of_channel_not_mem
      rw [Option.some.inj role]
      exact fun used => outside (List.mem_singleton.mp used)
    rw [List.getElem_append_right (by simp only [List.length_map,List.length_drop,length]; dsimp [k] at last; omega)]
    have index : n - ((suffix.drop skip).map (·.interactionsWith ch)).length = 0 := by
      simp only [List.length_map,List.length_drop,length]; omega
    simpa only [index,List.getElem_cons_zero] using silent

/-- The fourteen observer roles after the replaced spatial block retain their exact ledger. -/
theorem retained_observer_ledger (ch : RawChannel F) (outside : ch ≠ CommitmentDeclaration.channel.toRaw) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    (ordered.tables.drop 103).flatMap (·.interactionsWith ch) = (suffix.drop 5).flatMap (·.interactionsWith ch) :=
  ordered_observer_slice execution bounds routed data hint packets prepared 5 (by decide) ch outside

end SP1Clean.Export.NativeShard.SpatialReads
