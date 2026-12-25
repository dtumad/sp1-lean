module

public import SP1Clean.Export.CumulativeProjection
public import SP1Clean.Proofs.Operations.CumulativeFunding

/-! # A public natural read ceiling from one original dispatcher's physical rows

Any ensemble carrying the genuine guarded WRITE dispatcher may install this observer.
The public limit bounds the sum of its actual active payload lengths. Both shared buses
use their complete LogUp occurrence bounds and the very same projected witness.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.CumulativeInstallation
open Circuit Air.Flat CumulativeBudget WriteEffects
attribute [local instance 2000] FiniteField.instDecidableEq
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (slot : TableSlot base.tables dispatchComponent)

/-- The exact gated inputs published by the original dispatcher. -/
@[expose] def readSource (w : EnsembleWitness base) : List (Source p) :=
  (sourceRows base slot w).map fun r => (ReadSource.receipt r.1,r.2)

attribute [local irreducible] valueFromOffset ReadSource.receipt

/-- Original guarded row assertions force every published source gate to be Boolean. -/
theorem source_bits (w : EnsembleWitness base) (ok : w.Constraints) :
    ∀ x ∈ readSource base slot w, IsBool x.2 := by
  intro x m
  change x ∈ (sourceRows base slot w).map (fun r => (ReadSource.receipt r.1,r.2)) at m
  obtain ⟨a,member,rfl⟩ := List.mem_map.mp m
  let t := slot.table w
  change a ∈ t.table.map (fun row => valueFromOffset ReadSource.Input 0 (t.environment row)) at member
  obtain ⟨row,here,rfl⟩ := List.mem_map.mp member
  let env := t.environment row
  let r := varFromOffset ReadSource.Input (F := ZMod p) 0
  have checked := slot.table_constraints w ok row here
  rw [slot.table_component] at checked
  have bit := Guarded.activity_of_constraints dispatchCircuit dispatchGuardSupported r (size ReadSource.Input) env
    ((Component.constraintsHold_iff _).mp checked)
  rw [Guarded.eval_activity,eval_varFromOffset_valueFromOffset] at bit
  exact bit

/-- The dispatcher-decorated prefix contains no funding for its fresh accumulator state. -/
theorem marked_state (w : EnsembleWitness (marked base slot)) :
    w.interactionsWith (stateChannel (names base)).toRaw = [] := by
  let ch := (stateChannel (p := p) (names base)).toRaw
  have prior : ∀ c ∈ base.channels, c ≠ ch := by
    intro c used eq
    have fresh := (Names.fresh_names (base.channels.map (·.name) ++ base.tables.map (·.circuit.name))).2.1
    subst c
    exact fresh (List.mem_append_left _ (List.mem_map_of_mem (f := RawChannel.name) used))
  have quiet := verifier_silent base slot ch prior w
  change w.verifierInteractionsWith ch ++ w.tables.flatMap (·.interactionsWith ch) = []
  rw [quiet,List.nil_append,List.flatMap_eq_nil_iff]
  intro t member
  apply t.interactionsWith_nil_of_channel_not_mem
  have old := EnsembleWitness.component_mem_tables_of_mem member
  change t.component ∈ base.tables.set slot.index.val (ReadSource.component (names base)) at old
  rcases List.mem_or_eq_of_mem_set old with regular | replacement
  · exact fun used => prior ch (base.tables_channels _ regular used) rfl
  · rw [replacement,ReadSource.channels]
    intro m
    rcases List.mem_append.mp m with before | now
    · have used : ch ∈ base.channels := by
        apply base.tables_channels _ (List.getElem_mem slot.index.isLt)
        rwa [slot.component_eq]
      exact prior ch used rfl
    · exact names_distinct base (congrArg RawChannel.name (List.mem_singleton.mp now)).symm

/-- Constraints, physical ledger fit and balance on this extended witness force the public read
limit on the actual dispatcher in its projection; the input ceiling may be any natural. -/
theorem project_read_bound (limit : ℕ) (w : EnsembleWitness (assembly base slot #v[limit] (by decide)))
    (free : LookupFree base.tables) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    activeReads (readSource base slot (project base slot w)) ≤ limit := by
  let name := names base
  let old := project base slot w
  let work := readSource base slot old
  let lay := appended base slot #v[limit] (by decide)
  have suffix := lay.suffix_components w
  obtain ⟨a,tail,parts,aEq,tails⟩ := List.map_eq_cons_iff.mp suffix
  obtain ⟨t,rfl,tEq⟩ := List.map_eq_singleton_iff.mp tails
  have inWhole (x : Table (ZMod p)) (m : x ∈ [a,t]) : x ∈ w.tables :=
    List.mem_of_mem_drop (parts ▸ m)
  let rs := a.table.map fun row => valueFromOffset Addition 0 (a.environment row)
  have localRows : ∀ r ∈ rs, IsBool r.active ∧ AddressSum.Spec r.sum := by
    intro r member
    obtain ⟨row,m,rfl⟩ := List.mem_map.mp member
    have holds := checked a (inWhole _ List.mem_cons_self) row m
    rw [aEq] at holds
    exact addition_checked name _ holds
  let charge := chargeChannel (p := p) name
  let state := stateChannel (p := p) name
  have debit : a.interactionsWith charge.toRaw = rs.map fun r => charge.pulledIfValue r.active r.receipt := by
    rw [List.map_eq_flatMap]
    simp only [Table.interactionsWith,rs,List.flatMap_map,aEq]
    exact List.flatMap_congr fun row _ => addition_charge name (names_distinct base) _
  have moves : a.interactionsWith state.toRaw = steps name rs := by
    simp only [Table.interactionsWith,steps,rs,List.flatMap_map,aEq]
    exact List.flatMap_congr fun row _ => addition_states name (names_distinct base) _
  obtain ⟨last,cap,stop⟩ := single_terminal name limit t tEq (checked t (inWhole _ (by simp)))
  have terminalSilent : t.interactionsWith charge.toRaw = [] := by
    apply t.interactionsWith_nil_of_channel_not_mem
    rw [tEq]
    change charge.toRaw ∉ [state.toRaw,state.toRaw]
    have ne : charge.toRaw ≠ state.toRaw := fun eq => names_distinct base (congrArg RawChannel.name eq)
    simp [ne]
  have born : (lay.project w).interactionsWith charge.toRaw = work.map (fun r => charge.pushedIfValue r.2 r.1) := by
    rw [issued_ledger]
    simp only [work,readSource,List.map_map]
    rfl
  have all := EnsembleWitness.balancedChannels_of_balanced fit raw
  have paid := all charge.toRaw (List.mem_cons_of_mem _ List.mem_cons_self)
  have sealed := all state.toRaw List.mem_cons_self
  change BalancedInteractions (w.interactionsWith charge.toRaw) at paid
  change BalancedInteractions (w.interactionsWith state.toRaw) at sealed
  rw [lay.ledger,parts,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,terminalSilent,List.append_nil,List.append_nil,born,debit] at paid
  rw [lay.ledger,parts,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,marked_state,List.nil_append,moves,stop] at sealed
  exact (charged_total name 0 last work rs (source_bits base slot old ((stage base slot).constraints w free checked)) localRows paid sealed).trans_le cap.2

end SP1Clean.Export.CumulativeInstallation
