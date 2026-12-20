module

public import SP1Clean.Export.BoundaryPayloadSourceCells
import SP1Clean.Export.NativeHintWordCharges
import SP1Clean.Export.WriteDirectCalls
import SP1Clean.Export.SpatialAllocationSoundness
import SP1Clean.Export.SpatialHintWordCharges

/-! # The two host publishers on the recovered execution witness

The new signed headers read the existing HINT_READ handler and WRITE dispatcher
at their original physical positions. The equalities include disabled rows.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness BoundaryPayload WriteEffects WriteObservationAssembly
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

private theorem guarded_eq (I : TypeMap) [ProvableType I] {a b : Table SP1Field} (cells : a.table = b.table) :
    guardedInputs I a = guardedInputs I b := by
  unfold guardedInputs
  rw [cells]
  apply List.map_congr_left
  exact fun _ _ => ProvableType.valueFromOffset_congr (ProvablePair I field) 0 (fun _ _ => rfl)

private theorem hint_projection (env : Environment SP1Field) (r : Var HostHintReadChip.RowInput SP1Field) :
    (env r.2,eval env (HostSources.hint r.1)) =
      ((eval env r).2,HostSources.hint (eval env r).1) := by
  rcases r with ⟨⟨⟨high,low,code,arg1,arg2,result⟩,previous,node,span,lastIndex,lastValue⟩,active⟩
  simp only [HostSources.hint,HostHintReadChip.RowInput,circuit_norm]

private theorem write_projection (env : Environment SP1Field) (r : Var (ProvablePair Dispatch field) SP1Field) :
    (env r.2,eval env (HostSources.write r.1)) =
      ((eval env r).2,HostSources.write (eval env r).1) := by
  simp only [HostSources.write,circuit_norm]

attribute [local irreducible] varFromOffset valueFromOffset

/-- Every original header row agrees with its native HINT decoder, including the raw gate. -/
theorem host_hint_occurrences (w : EnsembleWitness (prior ctx)) :
    let host := hostObserver ctx (HintPeaks.readWitness ctx w)
    hostOccurrences ctx w .hintRead = (guardedInputs HostHintReadChip.Inputs
      (HostHintReadLocal.handlerTable (nativeHost host))).map (fun r => (r.2,HostSources.hint r.1)) := by
  intro host
  let t := (sourceSlot ctx (.inr .hintRead)).table w
  have index : (sourceSlot ctx (.inr .hintRead)).index.val = 63 := TableSlot.ofGetElem?_index _
  have same := (observer_hint_cells ctx (HintPeaks.readWitness ctx w)).trans (read_cells ctx w ⟨63,by decide⟩ (by decide))
  have cells : (HostHintReadLocal.handlerTable (nativeHost host)).table = t.table := by
    refine same.trans ?_
    unfold t TableSlot.table
    simp only [index]
  rw [guarded_eq HostHintReadChip.Inputs cells,guardedInputs,List.map_map]
  change t.table.map _ = _
  apply List.map_congr_left
  intro a _
  apply (hint_projection (t.environment a) (varFromOffset HostHintReadChip.RowInput 0)).trans
  exact congrArg (fun r : HostHintReadChip.RowInput SP1Field => (r.2,HostSources.hint r.1))
    (eval_varFromOffset_valueFromOffset HostHintReadChip.RowInput 0 _)

/-- Every original dispatcher row contributes the same request and the same physical activity. -/
theorem host_write_occurrences (w : EnsembleWitness (prior ctx)) :
    let host := hostObserver ctx (HintPeaks.readWitness ctx w)
    hostOccurrences ctx w .write = (guardedInputs Dispatch
      ((slot ctx.image ctx.source ctx.target _ 8).table (observed host))).map (fun r => (r.2,HostSources.write r.1)) := by
  intro host
  let t := (sourceSlot ctx (.inr .write)).table w
  have index : (sourceSlot ctx (.inr .write)).index.val = 106 := TableSlot.ofGetElem?_index _
  have same := (HostResources.observer_rows ctx (HintPeaks.readWitness ctx w) 8).trans (read_cells ctx w ⟨106,by decide⟩ (by decide))
  have cells : ((slot ctx.image ctx.source ctx.target _ 8).table (observed host)).table = t.table := by
    refine same.trans ?_
    unfold t TableSlot.table
    simp only [index]
  rw [guarded_eq Dispatch cells,guardedInputs,List.map_map]
  change t.table.map _ = _
  apply List.map_congr_left
  intro a _
  apply (write_projection (t.environment a) (varFromOffset (ProvablePair Dispatch field) 0)).trans
  exact congrArg (fun r : Dispatch SP1Field × SP1Field => (r.2,HostSources.write r.1))
    (eval_varFromOffset_valueFromOffset (ProvablePair Dispatch field) 0 _)

private theorem host_bool (f : HostSources.Family) (env : Environment SP1Field)
    (valid : (HostSources.original (HostResources.names ctx) f).operations.ConstraintsHold env) :
    let c := HostSources.original (HostResources.names ctx) f
    IsBool (env ((HostSources.projection (HostResources.names ctx) f).gate c.rowInputVar c.rowOffset)) := by
  cases f with
  | hintRead =>
    let same := CumulativeBudget.HintSource.sameRows (p := SP1Prime) (HostResources.names ctx)
    change (CumulativeBudget.HintSource.component (HostResources.names ctx)).operations.ConstraintsHold env at valid
    have old : HostHintReadChip.component.operations.ConstraintsHold env := by
      simpa only [Operations.ConstraintsHold,same.constraints,same.lookups] using valid
    rw [Component.constraintsHold_iff] at old
    exact Guarded.activity_of_constraints HostHintReadChip.circuit inferInstance
      (varFromOffset HostHintReadChip.RowInput 0) (size HostHintReadChip.RowInput) env old
  | write =>
    let same := CumulativeBudget.ReadSource.sameRows (p := SP1Prime) (HostResources.names ctx)
    change (CumulativeBudget.ReadSource.component (HostResources.names ctx)).operations.ConstraintsHold env at valid
    have old : dispatchComponent.operations.ConstraintsHold env := by
      simpa only [Operations.ConstraintsHold,same.constraints,same.lookups] using valid
    rw [Component.constraintsHold_iff] at old
    exact Guarded.activity_of_constraints dispatchCircuit inferInstance
      (varFromOffset (ProvablePair Dispatch field) 0) (size (ProvablePair Dispatch field)) env old

/-- The original source constraints force the activity bit even on disabled physical rows. -/
theorem host_gate_bits (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (f : HostSources.Family) (g) (mem : g ∈ hostOccurrences ctx w f) : IsBool g.1 := by
  let slot := sourceSlot ctx (.inr f)
  let t := slot.table w
  obtain ⟨cells,present,rfl⟩ := List.mem_map.mp mem
  have ok := slot.table_constraints w checked cells present
  change t.component.operations.ConstraintsHold (t.environment cells) at ok
  rw [show t.component = HostSources.original (HostResources.names ctx) f from slot.table_component w] at ok
  exact host_bool ctx f (t.environment cells) ok

private theorem selected {A : Type} (rows : List (A × SP1Field)) (header : A → HostHeader SP1Field) :
    (((rows.map fun r => (r.2,header r.1)).filter fun r => r.1 = 1).map Prod.snd) =
      (enabledInputs rows).map header := by
  simp only [enabledInputs,List.filter_map,List.map_map,Function.comp_def]
  apply congrArg (List.map _)
  apply List.filter_congr
  exact fun _ _ => decide_eq_decide.mpr Iff.rfl

private theorem hint_inputs (t : Table SP1Field) :
    enabledInputs (guardedInputs HostHintReadChip.Inputs t) =
      (HostHintReadCoverage.activeEnvs t t.data).map HostHintReadCoverage.input := by
  unfold enabledInputs guardedInputs HostHintReadCoverage.activeEnvs
  simp only [List.filter_map,List.map_map,Function.comp_def,Table.environment]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro row _
  exact decide_eq_decide.mpr (congrArg (· = 1) (HostHintReadCoverage.decoded_activity _).symm).to_iff

attribute [local irreducible] guardedInputs enabledInputs HostSources.hint HostSources.write
  HintPeaks.readWitness HintPeaks.assembly

/-- Precisely the active native HINT_READ and WRITE records contribute to the signed host sum. -/
theorem host_records (w : EnsembleWitness (prior ctx)) :
    let host := hostObserver ctx (HintPeaks.readWitness ctx w)
    let hints := HostHintReadLocal.handlerTable (nativeHost host)
    hostRecords ctx w =
      (HostHintReadCoverage.activeEnvs hints hints.data).map (fun e => HostSources.hint (HostHintReadCoverage.input e)) ++
      (physicalDispatches (observed host)).map HostSources.write := by
  intro host hints
  simp only [hostRecords,hostFamilies,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.filter_append,List.map_append]
  rw [host_hint_occurrences,host_write_occurrences]
  let h := guardedInputs HostHintReadChip.Inputs hints
  let ds := guardedInputs Dispatch ((slot ctx.image ctx.source ctx.target _ 8).table (observed host))
  have hsel := selected h HostSources.hint
  have dsel := selected ds HostSources.write
  have decoded := congrArg (List.map HostSources.hint) (hint_inputs hints)
  rw [List.map_map] at decoded
  exact congrArg₂ List.append (hsel.trans decoded) dsel

end SP1Clean.Export.NativeShard.SpatialReads.Payload
