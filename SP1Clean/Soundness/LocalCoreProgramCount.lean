module

public import SP1Clean.Soundness.LocalCoreRows
public import ToClean.Air.WeightedBalance
import ToClean.Air.MessageFilter
import Mathlib.Data.List.Flatten

/-! # Natural multiplicity of the fixed Program ROM

The sole supplier of instructions is its original physical ROM slot. All remaining
Program occurrences are idle or unit fetches. Sum the signed balances of every decoded
instruction and use the complete physical Program ledger's fit to exclude field wrap.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.LocalCore
open Circuit Air.Flat Semantics Channels

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

variable {image : ProgramImage} {source : ExecutionSnapshot} (w : EnsembleWitness (ensemble (p := p) image source))

/-- Complete Program ledger of all physical components except the fixed supplier. -/
@[expose] noncomputable def programRequests :=
  (w.tables.eraseIdx 6).flatMap (·.interactionsWith programChannel.toRaw)

private theorem program_slot_perm : (programTable w :: w.tables.eraseIdx 6).Perm w.tables :=
  List.getElem_cons_eraseIdx_perm _

private theorem program_ledger_perm :
    ((programTable w).interactionsWith programChannel.toRaw ++ programRequests w).Perm
      (w.interactionsWith programChannel.toRaw) := by
  change List.Perm _ (_ ++ _)
  rw [show w.verifierInteractionsWith programChannel.toRaw = [] from verifier_program_silent image source _,List.nil_append]
  exact (program_slot_perm w).flatMap (fun t _ => List.Perm.refl (t.interactionsWith programChannel.toRaw))

private theorem requests_are_pulls (constraints : w.Constraints) :
    ∀ i ∈ programRequests w, i.mult = 0 ∨ i.Pull := by
  intro i member
  obtain ⟨table,other,emitted⟩ := List.mem_flatMap.mp member
  have perm := program_slot_perm w
  have present := perm.mem_iff.mp (List.mem_cons_of_mem _ other)
  have named := ((perm.map fun t => t.component.circuit.name).nodup_iff.mpr w.tables_unique_names)
  have different : table.component ≠ FixedProgramProvider.Preprocessed.component image := by
    intro same
    have name : (programTable w).component.circuit.name = table.component.circuit.name := by rw [programTable_component,same]
    apply (List.nodup_cons.mp named).1
    change (programTable w).component.circuit.name ∈ _
    rw [name]
    exact List.mem_map_of_mem other
  have registered : table.component ∈ (ensemble image source).tables := by
    rw [← w.tables_map_component]
    exact List.mem_map_of_mem present
  have shape := (component_program_source image source table.component registered).resolve_left different
  obtain ⟨row,stored,atRow⟩ := List.mem_flatMap.mp emitted
  exact shape table.data row (constraints table present row stored) i atRow

/-- Every active ordinary row incurs exactly one unit fetch in the physical batch. -/
theorem ordinary_program_requests (constraints : w.Constraints) :
    LogUpBalanced.unitRequests ((instructionTables w).flatMap (·.interactionsWith programChannel.toRaw)) =
      (activeInstructionRows w).length := by
  have aligned := congrArg (List.map TypedInteraction.raw)
    (decodedInstructionInteractionsWith_eq_tables w.data programChannel (instructionTables_aligned w))
  simp only [List.map_flatMap,typedTableInteractionsWith_raw,decodedInstructionInteractionsWith,
    DecodedInstructionRow.interactionsWith_raw] at aligned
  let fetch (row : DecodedInstructionRow p) :=
    programChannel.pulledIfValue (row.toChipRow w.data).is_real (programMessageOfView (row.toChipRow w.data).view)
  have ledger : (instructionTables w).flatMap (·.interactionsWith programChannel.toRaw) =
      (instructionRows w).map fetch := by
    rw [← aligned, List.map_eq_flatMap]
    exact List.flatMap_congr (fun row present => supportedChip_programEmissionShape row.chip
      (mem_chip_of_mem_decodeInstructionTables present) w.data row.physical
      (instructionRows_constraints w constraints row present))
  rw [ledger,LogUpBalanced.unitRequests,List.countP_map,activeInstructionRows,← List.countP_eq_length_filter]
  apply List.countP_congr
  intro row _
  simp [fetch,Channel.pulledIfValue]

omit [Fact (2 ^ 24 < p)] in
private theorem system_program_requests {α : Type} (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (shared : table.data = data) (decode : Array (ZMod p) → α) (gate : α → ZMod p) (msg : α → ProgramMsg (ZMod p))
    (row : ∀ physical, typedInteractionValuesWith table.component.operations programChannel
      (Environment.fromArray physical data) = [TypedInteraction.pulledIfValue programChannel (gate (decode physical)) (msg (decode physical))]) :
    LogUpBalanced.unitRequests (table.interactionsWith programChannel.toRaw) =
      (activeSystemRows table decode gate).length := by
  let fetch (physical : Array (ZMod p)) := programChannel.pulledIfValue (gate (decode physical)) (msg (decode physical))
  have ledger : table.interactionsWith programChannel.toRaw = table.table.map fetch := by
    rw [Table.interactionsWith,List.map_eq_flatMap]
    apply List.flatMap_congr
    intro physical _
    rw [Table.environment, shared, ← typedInteractionValuesWith_raw,row]
    rfl
  rw [ledger,LogUpBalanced.unitRequests,List.countP_map,activeSystemRows,← List.countP_eq_length_filter,List.countP_map]
  apply List.countP_congr
  intro physical _
  simp [fetch,Channel.pulledIfValue]

/-- The two ECALL families likewise charge one unit fetch for every enabled row. -/
theorem ecall_program_requests :
    LogUpBalanced.unitRequests ((systemTable w 2).interactionsWith programChannel.toRaw) =
        (activeSystemRows (systemTable w 2) (haltRow w.data) (·.is_real)).length ∧
      LogUpBalanced.unitRequests ((systemTable w 3).interactionsWith programChannel.toRaw) =
        (activeSystemRows (systemTable w 3) (syscallInstrsRow w.data) (·.is_real)).length :=
  ⟨system_program_requests _ _ (w.same_data _ (systemTable_mem w 2)) _ _ _
    (haltRow_typedProgram_of_component _ w.data (systemTable_component w 2)),
   system_program_requests _ _ (w.same_data _ (systemTable_mem w 3)) _ _ _
    (syscallInstrsRow_typedProgram_of_component _ w.data (systemTable_component w 3))⟩

/-- On any accepting physical layout, summing the Program provider's actual counts gives
the exact natural number of active physical fetches. Public execution limits do not enter
the non-wrap argument. -/
theorem program_weight_eq_requests (constraints : w.Constraints)
    (fit : (w.interactionsWith programChannel.toRaw).length < p)
    (balanced : LogUpBalanced (w.interactionsWith programChannel.toRaw)) :
    (((programTable w).interactionsWith programChannel.toRaw).map Interaction.signedMult).sum.val =
      LogUpBalanced.unitRequests (programRequests w) := by
  have perm := program_ledger_perm w
  apply LogUpBalanced.natural_request_count _ (perm.length_eq.trans_lt fit) (requests_are_pulls w constraints)
  intro msg
  exact (balanceOf_perm perm).trans (balanced msg)

private theorem event_tables_sublist :
    (instructionTables w ++ [systemTable w 2, systemTable w 3]).Sublist (w.tables.eraseIdx 6) := by
  have length : w.tables.length = 61 := by rw [← w.same_length]; exact tables_length image source
  have ecall : [systemTable w 2, systemTable w 3].Sublist (w.tables.drop 57) := by
    rw [List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons (by omega)]
    exact ((List.nil_sublist _).cons_cons _).cons_cons _
  have later : [systemTable w 2,systemTable w 3].Sublist ((w.tables.drop 7).drop 25) := by
    have skipped := List.drop_sublist 25 ((w.tables.drop 7).drop 25)
    simp only [List.drop_drop] at skipped
    rw [List.drop_drop]
    exact ecall.trans skipped
  have covered := (List.Sublist.refl (instructionTables w)).append later
  unfold instructionTables at covered
  rw [List.take_append_drop] at covered
  rw [List.eraseIdx_eq_take_drop_succ]
  exact covered.trans (List.sublist_append_right ..)

/-- Every event in the physical tape consumes a distinct fetch occurrence. The field
total of the fixed ROM therefore bounds the entire tape in ordinary natural numbers. -/
theorem events_le_program_weight (constraints : w.Constraints)
    (fit : (w.interactionsWith programChannel.toRaw).length < p)
    (balanced : LogUpBalanced (w.interactionsWith programChannel.toRaw)) :
    (executionRows w).length ≤ (((programTable w).interactionsWith programChannel.toRaw).map Interaction.signedMult).sum.val := by
  rw [program_weight_eq_requests w constraints fit balanced]
  have counts : LogUpBalanced.unitRequests ((instructionTables w ++ [systemTable w 2,systemTable w 3]).flatMap
      (·.interactionsWith programChannel.toRaw)) = (executionRows w).length := by
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,LogUpBalanced.unitRequests,
      List.countP_append,executionRows,List.length_append,List.length_map]
    have sy := ecall_program_requests w
    change LogUpBalanced.unitRequests _ + (LogUpBalanced.unitRequests _ + LogUpBalanced.unitRequests _) = _
    rw [ordinary_program_requests w constraints,sy.1,sy.2]
    omega
  rw [← counts]
  apply List.Sublist.countP_le
  exact (event_tables_sublist w).flatMap _

end SP1Clean.Soundness.LocalCore
