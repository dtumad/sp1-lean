module

public import SP1Clean.Export.WriteAllocationWalks

/-! # Exact guarded message handoffs in an arbitrary native witness -/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Soundness WriteEffects WriteSourceRegistry
attribute [local instance 2000] FiniteField.instDecidableEq
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
attribute [local irreducible] base withSources preprocessing

/-- A physical output may depend on local witness cells. Agreement with its typed input
    on enabled rows suffices to recover the whole enabled message multiset. -/
theorem guarded_output_perm {M I J : TypeMap} [ProvableType M] [ProvableType I] [ProvableType J] (ch : Channel SP1Field M)
    (seen : EnsembleWitness (preprocessing image source target final)) (a b : Fin 19)
    (registered : ch.toRaw ∈ channels) (separate : ch.toRaw ≠ WriteProbe.readbackChannel.toRaw) (support : selectedSlots source target ch.toRaw = [a,b])
    (push : I SP1Field → M SP1Field) (pull : J SP1Field → M SP1Field) (output : Environment SP1Field → M SP1Field)
    (produced : ∀ env, (tables source target)[a.val].operations.interactionValuesWith ch.toRaw env =
      let r := valueFromOffset (ProvablePair I field) 0 env; [ch.pushedIfValue r.2 (output env)])
    (decoded : ∀ row ∈ ((slot image source target final a).table seen).table,
      let env := ((slot image source target final a).table seen).environment row
      let r := valueFromOffset (ProvablePair I field) 0 env
      r.2 = 1 → output env = push r.1)
    (consumed : ∀ env, (tables source target)[b.val].operations.interactionValuesWith ch.toRaw env =
      let r := valueFromOffset (ProvablePair J field) 0 env; [ch.pulledIfValue r.2 (pull r.1)])
    (left : ∀ r ∈ guardedInputs I ((slot image source target final a).table seen), IsBool r.2)
    (right : ∀ r ∈ guardedInputs J ((slot image source target final b).table seen), IsBool r.2)
    (paid : seen.BalancedChannel ch.toRaw) :
    ((enabledInputs (guardedInputs I ((slot image source target final a).table seen))).map push).Perm
      ((enabledInputs (guardedInputs J ((slot image source target final b).table seen))).map pull) := by
  let s := slot image source target final a
  let t := slot image source target final b
  let xs := (s.table seen).table
  let input := fun row => valueFromOffset (ProvablePair I field) 0 ((s.table seen).environment row)
  let payload := fun row => output ((s.table seen).environment row)
  let ys := guardedInputs J (t.table seen)
  have lhs : (s.table seen).interactionsWith ch.toRaw = xs.map (fun row => ch.pushedIfValue (input row).2 (payload row)) := by
    rw [List.map_eq_flatMap]
    simp only [Table.interactionsWith,xs,s.table_component seen]
    exact List.flatMap_congr fun row _ => produced _
  have rhs : (t.table seen).interactionsWith ch.toRaw = ys.map (fun r => ch.pulledIfValue r.2 (pull r.1)) := by
    rw [List.map_eq_flatMap]
    simp only [Table.interactionsWith,ys,guardedInputs,List.flatMap_map,t.table_component seen]
    exact List.flatMap_congr fun row _ => consumed _
  change BalancedInteractions (seen.interactionsWith ch.toRaw) at paid
  rw [fresh_slots_ledger seen _ registered separate,support] at paid
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at paid
  change BalancedInteractions ((s.table seen).interactionsWith ch.toRaw ++ (t.table seen).interactionsWith ch.toRaw) at paid
  rw [lhs,rhs] at paid
  have binary : ∀ row ∈ xs, IsBool (input row).2 := fun row present =>
    left _ (List.mem_map_of_mem (f := input) present)
  have perm := ch.gated_perm_of_balanced xs (fun row => (input row).2) payload
    ys Prod.snd (fun r => pull r.1) binary right paid
  have selected : ((xs.filter fun row => decide ((input row).2 = 1)).map payload) =
      (enabledInputs (guardedInputs I (s.table seen))).map push := by
    simp only [enabledInputs,guardedInputs,List.filter_map,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro row member
    obtain ⟨present,active⟩ := List.mem_filter.mp member
    exact decoded row present (of_decide_eq_true active)
  rw [selected] at perm
  simpa only [enabledInputs,List.map_map,Function.comp_def] using perm

/-- A complete two-slot guarded handoff preserves the multiset of whole enabled messages. -/
theorem guarded_slots_perm {M I J : TypeMap} [ProvableType M] [ProvableType I] [ProvableType J] (ch : Channel SP1Field M)
    (seen : EnsembleWitness (preprocessing image source target final)) (a b : Fin 19)
    (registered : ch.toRaw ∈ channels) (separate : ch.toRaw ≠ WriteProbe.readbackChannel.toRaw) (support : selectedSlots source target ch.toRaw = [a,b])
    (push : I SP1Field → M SP1Field) (pull : J SP1Field → M SP1Field)
    (produced : ∀ env, (tables source target)[a.val].operations.interactionValuesWith ch.toRaw env =
      let r := valueFromOffset (ProvablePair I field) 0 env; [ch.pushedIfValue r.2 (push r.1)])
    (consumed : ∀ env, (tables source target)[b.val].operations.interactionValuesWith ch.toRaw env =
      let r := valueFromOffset (ProvablePair J field) 0 env; [ch.pulledIfValue r.2 (pull r.1)])
    (left : ∀ r ∈ guardedInputs I ((slot image source target final a).table seen), IsBool r.2)
    (right : ∀ r ∈ guardedInputs J ((slot image source target final b).table seen), IsBool r.2)
    (paid : seen.BalancedChannel ch.toRaw) :
    ((enabledInputs (guardedInputs I ((slot image source target final a).table seen))).map push).Perm
      ((enabledInputs (guardedInputs J ((slot image source target final b).table seen))).map pull) := by
  exact guarded_output_perm ch seen a b registered separate support push pull
    (fun env => push (valueFromOffset (ProvablePair I field) 0 env).1)
    produced (fun _ _ _ => rfl) consumed left right paid

/-- Physical row-local validity transfers to the enabled typed inputs, retaining gate facts for all rows. -/
theorem guarded_table_facts {I : TypeMap} [ProvableType I] {t : Table SP1Field} {P : I SP1Field → Prop}
    (sound : ∀ row ∈ t.table, let x := valueFromOffset (ProvablePair I field) 0 (t.environment row)
      IsBool x.2 ∧ (x.2 = 1 → P x.1)) :
    (∀ x ∈ guardedInputs I t, IsBool x.2) ∧ ∀ x ∈ enabledInputs (guardedInputs I t), P x := by
  constructor
  · intro x m
    obtain ⟨row,present,rfl⟩ := List.mem_map.mp m
    exact (sound row present).1
  · intro x m
    obtain ⟨r,selected,rfl⟩ := List.mem_map.mp m
    obtain ⟨existsRow,on⟩ := List.mem_filter.mp selected
    obtain ⟨row,present,rfl⟩ := List.mem_map.mp existsRow
    exact (sound row present).2 (of_decide_eq_true on)

end SP1Clean.Export.WriteObservationAssembly
