module

public import SP1Clean.Proofs.Operations.HintOccupancyPhysical
public import ToClean.Air.GuardedDemandTable

/-! # Compiled suffix table and the two complete physical ledgers

Each original or padded input produces its own three occurrences. Aggregating the
guarded parent reads and counted child publications recovers exactly their active
signed sum, even when a child's reader count is zero.
-/

public section

open Clean hiding Table

namespace SP1Clean.HintNodeOccupancy
open Circuit Air.Flat Semantics WitnessGeneration
variable (limits : ResourceLimits)

/-- Compile the independently padded physical receiver table. -/
@[expose] def compiledTable (rows : List (Step SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) : Table SP1Field :=
  Table.ofInputs (stepComponent limits) (guardedRows rows) data ((guardedRows_length rows).trans_le fit) (fun _ => trivial)

theorem compiledTable_valid (rows : List (Step SP1Field)) (data : ProverData SP1Field) (fit)
    (checked : ∀ r ∈ rows, r.Valid limits) :
    (compiledTable limits rows data fit).Constraints ∧ (compiledTable limits rows data fit).Guarantees := by
  apply Table.ofInputs_valid
  exact guardedRows_all (Step.Valid limits) checked

private theorem distinct : (nodeTicket (p := SP1Prime)).toRaw ≠ (channel (p := SP1Prime)).toRaw :=
  fun eq => (by decide : "sp1.native.hint_suffix_node" ≠ "sp1.native.hint_suffix_occupancy") (congrArg RawChannel.name eq)

theorem compiled_ticket_sites (rows : List (Step SP1Field)) (data : ProverData SP1Field) (fit) :
    (compiledTable limits rows data fit).interactionsWith nodeTicket.toRaw = (guardedRows rows).map (fun r => nodeTicket.pulledIfValue r.2 r.1.node) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger (stepComponent limits) (guardedRows rows) data ((guardedRows_length rows).trans_le fit) (fun _ => trivial)
  intro env
  rw [Operations.interactionValuesWith_eq_filter, physical_values]
  simp [Step.values,Channel.pulledIfValue,Channel.pushedIfValue,Ne.symm distinct,Component.rowInput]
  exact ⟨rfl,rfl⟩

/-- The occupancy ledger contains two physical sites on every padded row. -/
@[expose] def Step.occupancySites (r : Step SP1Field × SP1Field) : List (Interaction SP1Field) :=
  [channel.pulledIfValue r.2 r.1.parent,channel.pushedIfValue (r.2*r.1.readers) r.1.child]

private theorem compiled_occupancy_sites (rows : List (Step SP1Field)) (data : ProverData SP1Field) (fit) :
    (compiledTable limits rows data fit).interactionsWith channel.toRaw = (guardedRows rows).flatMap Step.occupancySites := by
  apply Table.ofInputs_ledger (stepComponent limits) (guardedRows rows) data ((guardedRows_length rows).trans_le fit) (fun _ => trivial)
  intro env
  rw [Operations.interactionValuesWith_eq_filter,physical_values]
  simp [Step.values,Step.occupancySites,Channel.pulledIfValue,Channel.pushedIfValue,distinct,Component.rowInput]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem compiled_occupancy_count (rows : List (Step SP1Field)) (data : ProverData SP1Field) (fit) :
    ((compiledTable limits rows data fit).interactionsWith channel.toRaw).length = 2 * demandHeight rows.length := by
  rw [compiled_occupancy_sites,List.length_flatMap]
  change (((guardedRows rows).map fun _ => 2).sum) = _
  simp [guardedRows_length,Nat.mul_comm]

private theorem split_sum {α : Type} (rows : List α) (get put : α → Interaction SP1Field) (m : Array SP1Field) :
    balanceOf (rows.flatMap (fun r => [get r,put r])) m = balanceOf (rows.map get) m + balanceOf (rows.map put) m := by
  induction rows with
  | nil => simp [balanceOf]
  | cons r rows ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,balanceOf_cons,ih]
    abel

/-- The complete signed contribution of the two interleaved sites equals that of all
real parent reads followed by all real counted children. -/
theorem compiled_occupancy_sum (rows : List (Step SP1Field)) (data : ProverData SP1Field) (fit) (m : Array SP1Field) :
    balanceOf ((compiledTable limits rows data fit).interactionsWith channel.toRaw) m =
      balanceOf ((rows.map Step.parent).map channel.pulledValue ++ rows.map (fun r => channel.pushedIfValue r.readers r.child)) m := by
  have inactive : balanceOf (Step.occupancySites 0) m = 0 := by
    rw [Step.occupancySites,balanceOf_cons,balanceOf_cons]
    simp [Channel.pulledIfValue,Channel.pushedIfValue,Interaction.signedMult,balanceOf]
  rw [compiled_occupancy_sites,guardedRows_balanceOf rows Step.occupancySites m inactive,balanceOf_append]
  have split := split_sum rows (fun r => channel.pulledValue r.parent) (fun r => channel.pushedIfValue r.readers r.child) m
  simpa only [Step.occupancySites,one_mul,List.map_map,Function.comp_def,Channel.pulledIfValue,Channel.pulledValue] using split

end SP1Clean.HintNodeOccupancy
