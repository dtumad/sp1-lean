module

public import SP1Clean.Export.SpatialHostResources
public import SP1Clean.Proofs.Chips.HostHintReadChip.ResourceCharge

/-! # The two physical sources of host resource charges

Each ordered occurrence of the shared charge channel in the 121-table prefix comes from
a HINT_READ or WRITE header. Both inventories include arbitrary disabled rows.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat CumulativeBudget WriteEffects
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)

/-- One charge and its original gate per HINT header, in physical order. -/
@[expose] def hintWork (w : EnsembleWitness (base ctx)) : List (Source SP1Prime) :=
  let t := (hintSlot ctx).table w
  t.table.map fun row =>
    let r := valueFromOffset HintSource.Input 0 (t.environment row)
    (HintSource.receipt r.1,r.2)

/-- The stamped WRITE payload lengths at their original physical dispatcher. -/
abbrev readWork (w : EnsembleWitness (base ctx)) := CumulativeInstallation.readSource (base ctx) (dispatchSlot ctx) w

attribute [local irreducible] withEventCounter SpatialReads.assembly NativeShard.assembly valueFromOffset
  HintSource.receipt ReadSource.receipt

/-- The original HINT_READ position after adding its charge. -/
@[expose] def hintMeter : TableSlot (sources ctx).tables (HintSource.component (names ctx)) :=
  (prefixHint ctx).setSelf (HintSource.component (names ctx))

/-- The WRITE charge stays at its original position when HINT_READ is decorated. -/
@[expose] def readMeter : TableSlot (sources ctx).tables (ReadSource.component (names ctx)) :=
  (CumulativeInstallation.markedSlot (base ctx) (dispatchSlot ctx)).setOther
    (prefixHint ctx).index.val (HintSource.component (names ctx)) (by change (63 : ℕ) ≠ 106; decide)

private theorem quiet_verifier (w : EnsembleWitness (sources ctx)) :
    w.verifierInteractionsWith (chargeChannel (names ctx)).toRaw = [] := by
  let old := (retained ctx).transport w
  have silent := CumulativeInstallation.verifier_silent (base ctx) (dispatchSlot ctx) _ (fun ch h => (CumulativeInstallation.old_distinct (base ctx) ch h).1) old
  convert silent using 1
  simp only [EnsembleWitness.verifierInteractionsWith,Ensemble.verifierOperations,(retained ctx).data,
    (retained ctx).verifier,old]

private theorem freshSource {c : Component SP1Field} (slot : TableSlot (base ctx).tables c) :
    (chargeChannel (names ctx)).toRaw ∉ c.circuit.channels := by
  intro m
  have reg := (base ctx).tables_channels _ (List.getElem_mem slot.index.isLt)
  rw [slot.component_eq] at reg
  exact (CumulativeInstallation.old_distinct (base ctx) _ (reg m)).1 rfl

private theorem quiet_other (j : Fin (sources ctx).tables.length)
    (hn : j.val ≠ (hintSlot ctx).index.val) (wn : j.val ≠ (dispatchSlot ctx).index.val) :
    (chargeChannel (names ctx)).toRaw ∉ (sources ctx).tables[j.val].circuit.channels := by
  have size := (CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).length.trans (retained ctx).length
  let i : Fin (base ctx).tables.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt size.symm⟩
  let old := TableSlot.ofIndex (base ctx).tables i
  have same : (sources ctx).tables[j.val] = (base ctx).tables[i.val] := (retainedSourceSlot ctx old hn wn).component_eq
  rw [same]
  exact freshSource ctx old

private theorem hint_emissions (w : EnsembleWitness (sources ctx)) :
    ((hintMeter ctx).table w).interactionsWith (chargeChannel (names ctx)).toRaw =
      (hintWork ctx (sourceBase ctx w)).map
        (fun r => (chargeChannel (names ctx)).pushedIfValue r.2 r.1) := by
  let t := (hintMeter ctx).table w
  let old := (hintSlot ctx).table (sourceBase ctx w)
  have cells : old.table = t.table := (sourceLayout ctx).rows w (hintSlot ctx).index
  change t.interactionsWith (chargeChannel (names ctx)).toRaw = (old.table.map _).map _
  simp only [Table.interactionsWith,List.map_map,Function.comp_def,cells]
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  rw [show t.component = _ from (hintMeter ctx).table_component w]
  have issued := HintSource.issued (names ctx) (t.environment row) (freshSource ctx (hintSlot ctx))
  simpa only [Table.environment,valueFromOffset_fromArray] using issued

private theorem read_emissions (w : EnsembleWitness (sources ctx)) :
    ((readMeter ctx).table w).interactionsWith (chargeChannel (names ctx)).toRaw =
      (readWork ctx (sourceBase ctx w)).map
        (fun r => (chargeChannel (names ctx)).pushedIfValue r.2 r.1) := by
  let t := (readMeter ctx).table w
  let old := (dispatchSlot ctx).table (sourceBase ctx w)
  have cells : old.table = t.table := (sourceLayout ctx).rows w (dispatchSlot ctx).index
  change t.interactionsWith (chargeChannel (names ctx)).toRaw = ((old.table.map _).map _).map _
  simp only [Table.interactionsWith,List.map_map,Function.comp_def,cells]
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  rw [show t.component = _ from (readMeter ctx).table_component w]
  have issued := ReadSource.issued (names ctx) (t.environment row) (freshSource ctx (dispatchSlot ctx))
  simpa only [Table.environment,valueFromOffset_fromArray] using issued

/-- The shared charge ledger contains every HINT source occurrence before every WRITE
source occurrence, with the actual clock cells, payloads, gates and repetitions. -/
theorem issued_ledger (w : EnsembleWitness (sources ctx)) :
    w.interactionsWith (chargeChannel (names ctx)).toRaw =
      (hintWork ctx (sourceBase ctx w) ++ readWork ctx (sourceBase ctx w)).map
        (fun r => (chargeChannel (names ctx)).pushedIfValue r.2 r.1) := by
  have emitted := (hintMeter ctx).pair_ledger (readMeter ctx) (by change (63 : ℕ) < 106; decide) w
    (chargeChannel (names ctx)).toRaw (quiet_verifier ctx w) (quiet_other ctx)
  rw [emitted,hint_emissions,read_emissions,List.map_append]

/-- Neither original source changes running totals directly. -/
theorem state_silent (w : EnsembleWitness (sources ctx)) : w.interactionsWith (stateChannel (names ctx)).toRaw = [] := by
  have distinct : (stateChannel (p := SP1Prime) (names ctx)).toRaw ≠ (chargeChannel (names ctx)).toRaw :=
    fun eq => CumulativeInstallation.names_distinct (base ctx) (congrArg RawChannel.name eq).symm
  rw [← (retained ctx).ledger _ _ distinct]
  exact CumulativeInstallation.marked_state (base ctx) (dispatchSlot ctx) _

/-- Genuine HINT handler constraints gate their resource charge with a Boolean. -/
theorem hint_bits (w : EnsembleWitness (base ctx)) (checked : w.Constraints) : ∀ x ∈ hintWork ctx w, IsBool x.2 := by
  intro x m
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp m
  let slot := hintSlot ctx
  let t := slot.table w
  let env := t.environment row
  let r := varFromOffset HintSource.Input (F := SP1Field) 0
  have valid := slot.table_constraints w checked row member
  rw [slot.table_component] at valid
  have bit := Guarded.activity_of_constraints HostHintReadChip.circuit HostHintReadChip.guardSupported r (size HintSource.Input) env
    ((Component.constraintsHold_iff _).mp valid)
  rw [Guarded.eval_activity,eval_varFromOffset_valueFromOffset] at bit
  exact bit

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
