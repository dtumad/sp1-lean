module

public import SP1Clean.Export.WriteMixedFixedResources
public import SP1Clean.Export.WriteOriginalInstallation
public import SP1Clean.Proofs.Completeness.MixedHaltPadding
public import SP1Clean.Proofs.Completeness.HintHandlerTables
public import SP1Clean.Proofs.Completeness.HostControlTables

/-! # Constructing original control and HINT receiver tables from one mixed execution -/

public section

namespace SP1Clean.Export.WriteMixedControlTables
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry

/-- The original clock normalization, checkpoint Exit, HALT, ENTER/VERIFY and immutable queue receivers. -/
inductive Index
  | stateBump
  | haltPadding
  | halt
  | noop
  | hintRead
  | hintLength (empty : Bool)
  deriving DecidableEq

/-- Position in the original physical registry. -/
@[expose] def position : Index → Nat
  | .stateBump => 56
  | .haltPadding => 57
  | .halt => 64
  | .noop => 65
  | .hintRead => 63
  | .hintLength empty => if empty then 83 else 82

/-- Recognize the physical control-table slots. -/
@[expose] def indexAt (i : Nat) : Option Index := [.stateBump,.haltPadding,.halt,.noop,.hintRead,.hintLength false,.hintLength true].find? (fun k => position k == i)

/-- Actual components registered in the released-instruction supervisor. -/
@[expose] def component : Index → Component SP1Field
  | .stateBump => providerTableFor .stateBump
  | .haltPadding => HaltPaddingChip.component
  | .halt => HostCallReceivers.halt.component
  | .noop => HostNoopChip.component true
  | .hintRead => HostHintReadChip.component
  | .hintLength empty => HostHintLengthChip.component empty

variable (image : ProgramImage) (source target : ExecutionSnapshot) (finish : HostHintQueue.State SP1Field)

/-- Every generated control table occupies its registered supervisor position. -/
theorem registered_at (k : Index) : (base image source target finish).tables[position k]? = some (component k) := by
  rcases k with _ | _ | _ | _ | _ | (_ | _)
  · exact stateBump_at image source target finish
  · exact halt_at image source target finish
  all_goals
    rw [retained_at _ _ _ _ _ (by decide) (by decide) (by decide), HostFinalMemory.beforeChecks, HostLocalCore.tables,
      List.getElem?_append_right (by rw [List.length_set, ProtectedLocalCore.tables_length]; decide),
      List.length_set, ProtectedLocalCore.tables_length]
    rfl

private abbrev components := (base image source target finish).tables.drop 6

/-- The still-unconstructed original components after the clock, exit and HINT tables are installed. -/
def Remaining := (i : Fin (components image source target finish).length) →
  sourceAt (6 + i.val) = none → WriteMixedHostTables.indexAt (6 + i.val) = none → WriteMixedFixedResources.indexAt (6 + i.val) = none →
  indexAt (6 + i.val) = none → { t : Table SP1Field // t.component = (components image source target finish)[i] }

/-- The remaining table indices are exactly the Byte and range providers at positions 32–54. -/
theorem remaining_positions : ((List.range' 6 (components image source target finish).length).filter (fun i =>
    (sourceAt i).isNone && (WriteMixedHostTables.indexAt i).isNone && (WriteMixedFixedResources.indexAt i).isNone && (indexAt i).isNone)) =
    List.range' 32 23 := by
  rw [List.length_drop,base_length]; decide

/-- Only the twenty-three Byte and range providers remain. -/
theorem remaining_count : ((List.range' 6 (components image source target finish).length).filter (fun i =>
    (sourceAt i).isNone && (WriteMixedHostTables.indexAt i).isNone && (WriteMixedFixedResources.indexAt i).isNone && (indexAt i).isNone)).length = 23 := by
  rw [remaining_positions, List.length_range']

variable {image source target finish} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field)

/-- The state companion of the original mixed register refresh and the endpoint-selected
legacy Exit table, together with HALT, the two no-effect calls and the three queue receivers. -/
@[expose] noncomputable def table : Index → Table SP1Field
  | .stateBump => (InstalledAssembly.bumpTables (MixedBumpInput.memoryRows (rows.map MixedCompiledRow.bumpInput))
      (MixedBumpInput.stateRows (rows.map MixedCompiledRow.bumpInput)) data (WriteMixedSourceTables.heights run routed).memory (WriteMixedSourceTables.heights run routed).state).2
  | .haltPadding => MixedHaltPadding.table source target data
  | .halt => ControlHandlers.haltTable run.1 data
  | .noop => ControlHandlers.noopTable run.1 data
  | .hintRead => HintHandlers.readTable run.1 data
  | .hintLength empty => HintHandlers.lengthTable run.1 empty data

/-- Exact physical row-index bounds of the seven control tables. HINT_LEN uses two
separately padded tables and HALT has its original unguarded height. -/
private def Fits (events : List ExecutionEvent) (rs : List MixedCompiledRow) (hs : List HintHandlers.Row) : Prop :=
  WitnessGeneration.demandHeight (MixedBumpInput.memoryRows (rs.map MixedCompiledRow.bumpInput)).length ≤ UInt64.size ∧
  WitnessGeneration.demandHeight (MixedBumpInput.stateRows (rs.map MixedCompiledRow.bumpInput)).length ≤ UInt64.size ∧
  (ControlHandlers.haltRows events).length ≤ UInt64.size ∧
  WitnessGeneration.demandHeight (ControlHandlers.noopRows events).length ≤ UInt64.size ∧
  WitnessGeneration.demandHeight (HintHandlers.readRows hs).length ≤ UInt64.size ∧
  ∀ empty, WitnessGeneration.demandHeight (HintHandlers.lengthRows empty hs).length ≤ UInt64.size

private instance (events : List ExecutionEvent) (rs : List MixedCompiledRow) (hs : List HintHandlers.Row) :
    Decidable (Fits events rs hs) := by unfold Fits; infer_instance

/-- Generate all seven control roles from the chronological instruction and HINT handler inputs. -/
def tables? (source target : ExecutionSnapshot) (events : List ExecutionEvent) (rs : List MixedCompiledRow)
    (hs : List HintHandlers.Row) (data : ProverData SP1Field) : Option (Index → Table SP1Field) :=
  if fits : Fits events rs hs then
    some fun
      | .stateBump => (InstalledAssembly.bumpTables (MixedBumpInput.memoryRows (rs.map MixedCompiledRow.bumpInput))
          (MixedBumpInput.stateRows (rs.map MixedCompiledRow.bumpInput)) data fits.1 fits.2.1).2
      | .haltPadding => MixedHaltPadding.table source target data
      | .halt => ControlHandlers.haltTableFrom events data fits.2.2.1
      | .noop => ControlHandlers.noopTableFrom events data fits.2.2.2.1
      | .hintRead => HostHintReadChip.tableFor (HintHandlers.readRows hs) data fits.2.2.2.2.1
      | .hintLength empty => HostHintLengthChip.tableFor empty (HintHandlers.lengthRows empty hs) data (fits.2.2.2.2.2 empty)
  else none

/-- Every checked control height follows from the execution and every returned role has
the same original cells and padding as the semantic compiler. -/
theorem tables?_of_execution :
    tables? source target events rows (HintHandlers.history image source events) data = some (table run routed data) := by
  have sizes := WriteMixedSourceTables.heights run routed
  obtain ⟨_,_,_,_,_,hh,ne,ns⟩ := ControlHandlers.tables_checked run.1 data
  obtain ⟨rh,rb,ls,_⟩ := HintHandlers.tables_heights run.1 data
  have fit : Fits events rows (HintHandlers.history image source events) :=
    ⟨sizes.memory,sizes.state,(ControlHandlers.halt_length run.1).trans (by decide),
      ne.symm.le.trans (ns.trans (by decide)),rh.symm.le.trans (rb.trans (by decide)),
      fun empty => (ls empty).1.symm.le.trans ((ls empty).2.trans (by decide))⟩
  rw [tables?,dite_eq_left fit]
  apply congrArg some
  funext k
  cases k <;> rfl

/-- The generated arrays have exactly their registered components. -/
theorem table_component (k : Index) : (table run routed data k).component = component k := by cases k <;> rfl

/-- Each generated control table satisfies its original physical circuit. -/
theorem table_valid (k : Index) : (table run routed data k).Constraints ∧ (table run routed data k).Guarantees := by
  cases k
  · obtain ⟨inputs,bumped,_,_,_,_,valid⟩ := admissibleExecution_mixedBumpInventory run.1
    rw [routeBumpInputs?,routed,Option.map_some] at bumped
    cases Option.some.inj bumped
    exact InstalledAssembly.bumpTables_stateValid _ _ data _ _ valid
  · have checked := MixedHaltPadding.checked source target data
    exact ⟨checked.1,checked.2.1⟩
  · have checked := ControlHandlers.tables_checked run.1 data
    exact ⟨checked.1,checked.2.1⟩
  · have checked := ControlHandlers.tables_checked run.1 data
    exact ⟨checked.2.2.1,checked.2.2.2.1⟩
  · have checked := HintHandlers.tables_checked run.1 data
    exact ⟨checked.1,checked.2.1⟩
  case hintLength empty => exact (HintHandlers.tables_checked run.1 data).2.2.1 empty

/-- Physical height of the nonempty clock-window refresh bucket or its zero-demand shape,
and the complementary zero-or-one row for the public Exit receipt. -/
theorem heights : (table run routed data .stateBump).length = WitnessGeneration.demandHeight (MixedBumpInput.stateRows (rows.map MixedCompiledRow.bumpInput)).length ∧
    (table run routed data .haltPadding).length = (if (SP1StateBoundary.haltCode source target).isNone then 1 else 0) :=
  ⟨InstalledAssembly.bumpTables_stateLength _ _ data _ _,(MixedHaltPadding.checked source target data).2.2⟩

/-- Install the seven generated control tables and delegate only the remaining physical positions. -/
noncomputable def install (remaining : Remaining image source target finish) : WriteMixedFixedResources.Remaining image source target finish :=
  fun i absent host fixed => match found : indexAt (6 + i.val) with
    | none => remaining i absent host fixed found
    | some k => ⟨table run routed data k,by
        have atSlot := registered_at image source target finish k
        have pos : position k = 6 + i.val := eq_of_beq (List.find?_some (p := fun it => position it == 6 + i.val) found)
        rw [pos,← List.getElem?_drop,List.getElem?_eq_getElem i.isLt] at atSlot
        exact (table_component run routed data k).trans (Option.some.inj atSlot).symm⟩

/-- The control constructors discharge their local checks regardless of the remaining slots. -/
theorem install_valid (remaining : Remaining image source target finish)
    (checked : ∀ i a h f n, let t := (remaining i a h f n).1; t.Constraints ∧ t.Guarantees) :
    ∀ i a h f, let t := (install run routed data remaining i a h f).1; t.Constraints ∧ t.Guarantees := by
  intro i a h f
  dsimp only [install]
  split
  · exact checked i a h f _
  · exact table_valid run routed data _

variable (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet) (header : SP1PublicIO SP1Field)
    (remaining : Remaining image source target finish)

/-- The real supervisor has exactly the generated control and hint row arrays. -/
theorem original_arrays (k : Index) :
    let fixed := install run routed data remaining
    let host := WriteMixedFixedResources.install run routed data hint packets fixed
    let w := WriteMixedSourceTables.ofExecution run routed finish data hint header (WriteMixedHostTables.install run.1 data host) packets
    (w.tables.map Table.table)[position k]? = some (table run routed data k).table := by
  intro fixed host w
  have location : 6 ≤ position k ∧ sourceAt (position k) = none ∧ WriteMixedHostTables.indexAt (position k) = none ∧
      WriteMixedFixedResources.indexAt (position k) = none ∧ indexAt (position k) = some k := by
    rcases k with _ | _ | _ | _ | _ | (_ | _)
    all_goals decide
  have size := (List.getElem?_eq_some_iff.mp (registered_at image source target finish k)).1
  let i : Fin ((base image source target finish).tables.drop 6).length := ⟨position k - 6,by rw [List.length_drop]; omega⟩
  have offset : 6 + i.val = position k := by dsimp only [i]; omega
  have absent : sourceAt (6 + i.val) = none := offset ▸ location.2.1
  have old : WriteMixedHostTables.indexAt (6 + i.val) = none := offset ▸ location.2.2.1
  have other : WriteMixedFixedResources.indexAt (6 + i.val) = none := offset ▸ location.2.2.2.1
  have found : indexAt (6 + i.val) = some k := offset ▸ location.2.2.2.2
  have physical : (w.tables.map Table.table)[6 + i.val]? = some ((WriteMixedHostTables.install run.1 data host i absent).1.table) :=
    WriteMixedSourceTables.remaining_arrays image source target finish rows (HintReadTransfers.history image source events)
      (WriteMixedSourceTables.heights run routed) data hint (WriteMixedHostTables.install run.1 data host) _ _ _ header i absent
  have same : (WriteMixedHostTables.install run.1 data host i absent).1 = table run routed data k := by
    dsimp only [WriteMixedHostTables.install]; split
    · dsimp only [host,WriteMixedFixedResources.install]; split
      · dsimp only [fixed,install]; split
        · rename_i missing; exact False.elim (by rw [found] at missing; cases missing)
        · rename_i _ h
          cases Option.some.inj (h.symm.trans found)
          rfl
      · rename_i _ h; exact False.elim (by rw [other] at h; cases h)
    · rename_i _ h; exact False.elim (by rw [old] at h; cases h)
  rwa [same,offset] at physical

/-- A physical native control table after receipt installation and canonical data replacement. -/
@[expose] def InstalledAt (full : EnsembleWitness (WriteObservationAssembly.preprocessing image source target finish)) (k : Index) (original : Table SP1Field) : Prop :=
  ∃ actual, full.tables[position k]? = some actual ∧ actual.component = component k ∧ actual.table = original.table ∧
    actual.data = full.data ∧ actual.Constraints ∧ actual.Guarantees ∧ ∀ ch, actual.interactionsWith ch = original.interactionsWith ch

private theorem transfer (k : Index) (i : Interaction SP1Field) (member : i.channel ∈ (component k).circuit.channels)
    {old fresh : ProverData SP1Field} (accepted : i.Guarantees old) : i.Guarantees fresh := by
  have every : ∀ ch ∈ (component k).circuit.channels, ∀ (item : Interaction SP1Field), item.channel = ch → item.Guarantees old → item.Guarantees fresh := by
    rcases k with _ | _ | _ | _ | _ | (_ | _)
    all_goals repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    all_goals first
      | exact fun _ mem => False.elim (List.not_mem_nil mem)
      | intro ⟨ch,_,_,_,_⟩ same valid; change ch = _ at same; subst ch; exact valid
  exact every _ member i rfl accepted

/-- The real control slots retain their generated traces, local assertions and complete physical
ledgers on the assembled witness, independently of the other original table generators. -/
theorem installed_at (suffix : List (Table SP1Field)) (registered : suffix.map Table.component = WriteObservationAssembly.tables source target) (k : Index) :
    let fixed := install run routed data remaining
    let host := WriteMixedFixedResources.install run routed data hint packets fixed
    let w := WriteMixedSourceTables.ofExecution run routed finish data hint header (WriteMixedHostTables.install run.1 data host) packets
    InstalledAt (WriteObservationAssembly.build w suffix registered) k (table run routed data k) := by
  intro fixed host w
  let original := table run routed data k
  have reg : original.component = component k := table_component run routed data k
  have atSlot := (registered_at image source target finish k).trans (congrArg some reg.symm)
  have outside : sourceAt (position k) = none := by
    rcases k with _ | _ | _ | _ | _ | (_ | _)
    all_goals decide
  obtain ⟨actual,located,comp,cells,shared⟩ := WriteObservationAssembly.build_original_cells w suffix registered atSlot outside
    (original_arrays run routed data hint packets header remaining k)
  have free := HostObserved.lookupFree (image := image) (source := source) (target := target) (final := finish) original.component (List.mem_of_getElem? atSlot)
  exact ⟨actual,located,comp.trans reg,cells,shared,WriteObservationAssembly.checks_of_original_cells comp cells (table_valid run routed data k) free
    (fun i member => transfer k i (reg ▸ member))⟩

end SP1Clean.Export.WriteMixedControlTables
