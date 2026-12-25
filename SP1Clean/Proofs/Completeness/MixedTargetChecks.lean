module

public import SP1Clean.Proofs.Completeness.MixedTargetMemory
public import SP1Clean.Soundness.FinalMemoryChecks

/-! # Building the native target-value consumers from the ordered terminal records

The two original checkers each consume every finalizer record of their own address kind.
The source and target snapshots determine the change selector. Active rows retain the full
clock, word, and address, and the table is padded to its real physical demand height.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.MixedTargetMemory

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Channels
open WriteProbe.SparseBoundary WitnessGeneration

/-- The two original target validator components as they appear in the native verifier. -/
@[expose] def checkComponent (target : MemorySnapshot) (ram : Bool) : Component SP1Field :=
  if ram then (FinalMemoryChecks.checkTables target)[1]'(by change 1 < 4; decide)
  else (FinalMemoryChecks.checkTables target)[0]'(by change 0 < 4; decide)

/-- Input payload type of the selected original target checker. -/
abbrev Payload (ram : Bool) : TypeMap := if ram then FinalRamCheck.Inputs else FinalRegisterCheck.Inputs

instance (ram : Bool) : ProvableType (Payload ram) := by
  cases ram <;> dsimp [Payload] <;> infer_instance

private instance : Hashable MemLoc := ⟨fun loc => hash loc.busAddress⟩

private def input (ram : Bool) (changed : Std.HashSet MemLoc) (record : MemoryMsg SP1Field) : Payload ram SP1Field :=
  let selected : SP1Field := if changed.contains (MemoryMsg.locOf record) then 1 else 0
  match ram with
  | false => ⟨record,selected⟩
  | true => ⟨record,selected⟩

/-- Unpadded target-check inputs in physical terminal order. -/
def checkerInputs (source target : MemorySnapshot) (ram : Bool) (rows : List (Terminal SP1Field)) : List (Payload ram SP1Field) :=
  let changed := Std.HashSet.ofList (source.changes target)
  (rows.filter (fun r => r.ram == ram)).map (fun r => input ram changed r.record)

/-- The full record and its change selector in either physical payload layout. -/
@[expose] def checkFields : (ram : Bool) → Payload ram SP1Field → FinalMemoryChange.Inputs SP1Field
  | false, row => row
  | true, row => ⟨row.record,row.selected⟩

/-- The physical input uses the complete terminal record and selects it precisely when
its tagged location occurs in the canonical difference of the two snapshots. -/
theorem checkerInputs_fields (source target : MemorySnapshot) (ram : Bool) (rows : List (Terminal SP1Field)) :
    ((checkerInputs source target ram rows).map (checkFields ram)) =
      (rows.filter (fun r => r.ram == ram)).map (fun r =>
        ⟨r.record,if MemoryMsg.locOf r.record ∈ source.changes target then 1 else 0⟩) := by
  cases ram <;> simp only [checkerInputs,List.map_map,Function.comp_def,input,checkFields,
    Std.HashSet.contains_ofList,List.contains_iff_mem]

private theorem inputs_length (source target : MemorySnapshot) (ram : Bool) (rows : List (Terminal SP1Field)) :
    (checkerInputs source target ram rows).length = (rows.filter (fun r => r.ram == ram)).length := by
  simp [checkerInputs]

/-- Compile every terminal exactly once on the corresponding native target-check component. -/
@[expose] def checkTable (source target : MemorySnapshot) (ram : Bool) (rows : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fit : demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size) : Table SP1Field :=
  match ram with
  | false => Table.ofInputs (checkComponent target false) (guardedRows (checkerInputs source target false rows)) data
      ((guardedRows_length _).trans_le (by rw [inputs_length]; exact fit)) (fun _ => trivial)
  | true => Table.ofInputs (checkComponent target true) (guardedRows (checkerInputs source target true rows)) data
      ((guardedRows_length _).trans_le (by rw [inputs_length]; exact fit)) (fun _ => trivial)

/-- Every target validator uses the same padded RAM or register key count as its finalizer. -/
theorem checkTable_length (source target : MemorySnapshot) (ram : Bool) (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fit) :
    (checkTable source target ram rows data fit).length = demandHeight (rows.filter (fun r => r.ram == ram)).length := by
  cases ram
  · exact (Table.ofInputs_length (checkComponent target false) _ data _ (fun _ => trivial)).trans
      ((guardedRows_length (F := SP1Field) (checkerInputs source target false rows)).trans (congrArg demandHeight (inputs_length ..)))
  · exact (Table.ofInputs_length (checkComponent target true) _ data _ (fun _ => trivial)).trans
      ((guardedRows_length (F := SP1Field) (checkerInputs source target true rows)).trans (congrArg demandHeight (inputs_length ..)))

private theorem reg_input (source target : MemorySnapshot) (r : Terminal SP1Field) (valid : FinalRegisterValue.Spec target r.record) (d : ProverData SP1Field) (h : ProverHint SP1Field) :
    (FinalRegisterCheck.circuit target).ProverAssumptions (input false (Std.HashSet.ofList (source.changes target)) r.record,1) d h := by
  let built := input false (Std.HashSet.ofList (source.changes target)) r.record
  have generated : FinalRegisterCheck.populate? source target r.record = some (built,1) := by
    by_cases changed : MemoryMsg.locOf r.record ∈ source.changes target <;>
      simp [built, input, FinalRegisterCheck.populate?, FinalRegisterValue.populate?, valid, Std.HashSet.contains_ofList, changed]
  exact (FinalRegisterCheck.populate?_sound source target r.record _ generated d h).1

private theorem ram_input (source target : MemorySnapshot) (r : Terminal SP1Field) (valid : FinalRamValue.Spec target r.record) (d : ProverData SP1Field) (h : ProverHint SP1Field) :
    (FinalRamCheck.circuit target).ProverAssumptions (input true (Std.HashSet.ofList (source.changes target)) r.record,1) d h := by
  let built := input true (Std.HashSet.ofList (source.changes target)) r.record
  have generated : FinalRamCheck.populate? source target r.record = some (built,1) := by
    by_cases changed : MemoryMsg.locOf r.record ∈ source.changes target <;>
      simp [built, input, FinalRamCheck.populate?, FinalRamValue.populate?, valid, Std.HashSet.contains_ofList, changed]
  exact (FinalRamCheck.populate?_sound source target r.record _ generated d h).1

/-- The original active and padding rows satisfy both constraints and interaction guarantees. -/
theorem checkTable_valid (source target : MemorySnapshot) (ram : Bool) (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fit)
    (checked : ∀ r ∈ rows, if r.ram then FinalRamValue.Spec target r.record else FinalRegisterValue.Spec target r.record) :
    (checkTable source target ram rows data fit).Constraints ∧ (checkTable source target ram rows data fit).Guarantees := by
  cases ram <;> unfold checkTable <;> apply Table.ofInputs_valid <;> intro row member
  all_goals
    rcases List.mem_append.mp member with active | padding
    · obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp active
      unfold checkerInputs at inside
      obtain ⟨r,used,rfl⟩ := List.mem_map.mp inside
      obtain ⟨listed,tag⟩ := List.mem_filter.mp used
      have ready := checked r listed
      rw [eq_of_beq tag] at ready
      first | exact reg_input source target r ready _ _ | exact ram_input source target r ready _ _
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp padding
      exact ⟨Or.inl rfl,fun h => (zero_ne_one h).elim⟩

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (keys : List ℕ) (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- Build the actual target validator from the mixed tape at its physical demand height. -/
@[expose] noncomputable def fromExecution (ram : Bool) : Table SP1Field :=
  let tape := MixedMemoryHistory.stream image source events rows
  checkTable source.sail.memorySnapshot target.sail.memorySnapshot ram (terminals source.sail.memorySnapshot tape keys data hint) data
    (terminal_count_fit ram _ _ _ (MixedMemoryHistory.canonical run routed) data hint)

/-- The generated native target checkers require only the real bounded execution and its routing. -/
theorem fromExecution_valid (ram : Bool) :
    (fromExecution run routed keys data hint ram).Constraints ∧ (fromExecution run routed keys data hint ram).Guarantees :=
  checkTable_valid _ _ ram _ data _ (fun _ used => terminal_spec run routed keys data hint used)

end SP1Clean.TraceGen.MixedTargetMemory
