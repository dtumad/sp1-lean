module

public import SP1Clean.Export.WriteMixedHostRegistry
import SP1Clean.Export.WriteMixedSourceRecords
import ToClean.Air.DemandHeightInterval
public import SP1Clean.Proofs.Completeness.MixedCommitLedger
import SP1Clean.Proofs.Completeness.ExecutionObservationEndpoint

/-! # Installing the commitment and ordinary observation witnesses in the original supervisor

All 22 tables come from the actual mixed execution. The residual provider family ranges only
over positions left open by the boundary, Memory, commitment and ordinary observation compilers.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedHostTables

open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard
open WitnessGeneration
open SP1Clean.OrdinaryObservation (startFor history terminalInput Mode paddedTable)

variable {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution limits SP1Prime image source target events)

/-- The ordered physical inputs of a commitment bank. -/
@[expose] def bankRows (d : Bool) : List CommitBanks.Entry :=
  (CommitBanks.rows? d 0 (source.host.bank d) (CommitBanks.calls d events)).get (by
    obtain ⟨rows, routed, _⟩ := CommitBanks.of_execution run d
    exact Option.isSome_iff_exists.mpr ⟨rows,routed⟩)

theorem bankRows_eq (d : Bool) :
    CommitBanks.rows? d 0 (source.host.bank d) (CommitBanks.calls d events) = some (bankRows run d) :=
  (Option.some_get _).symm

private def lastState (d : Bool) (events : List ExecutionEvent) (target : ExecutionSnapshot) :=
  CommitBanks.stateAt ((CommitBanks.calls d events).foldl (fun _ c => c.clock) 0) (target.host.bank d)

private theorem bankFacts (d : Bool) :
    (∀ r ∈ bankRows run d, HostCommitChip.ProverAssumptions d r.1 r.2) ∧
    (bankRows run d).map (fun r => r.2.call) = (CommitBanks.calls d events).map CommitBanks.message ∧
    HostCommitBoundary.TerminalSpec (lastState d events target) := by
  obtain ⟨rs, routed, valid, handoff, last, _⟩ := CommitBanks.of_execution run d
  obtain rfl := Option.some.inj ((bankRows_eq run d).symm.trans routed)
  exact ⟨valid, handoff, last⟩

theorem bankLaneFits (d : Bool) (slot : Fin 8) :
    demandHeight (CommitBanks.lane slot (bankRows run d)).length ≤ UInt64.size :=
  CommitBanks.lane_fits run d (bankFacts run d).2.1 slot

private def builtBank (d : Bool) (data : ProverData SP1Field) :=
  CommitBanks.bankTable d (bankRows run d) (lastState d events target) data
    (bankLaneFits run d)

private noncomputable def ordinaryRows : List RoutedEvent :=
  (routeObservations? (policy SP1Prime image) image.program (fun _ => 0) source.realize events).get (by
    obtain ⟨rs, emitted, _⟩ := admissibleExecution_routeObservations run
    exact Option.isSome_iff_exists.mpr ⟨rs,emitted⟩)

private theorem ordinaryRows_eq :
    routeObservations? (policy SP1Prime image) image.program (fun _ => 0) source.realize events = some (ordinaryRows run) :=
  (Option.some_get _).symm

private theorem ordinaryFits :
    (ordinaryRows run).length + demandPadding (ordinaryRows run).length ≤ UInt64.size := by
  obtain ⟨rs, emitted, _, _, fit, _⟩ := admissibleExecution_observationWitness run (.empty _)
  obtain rfl := Option.some.inj ((ordinaryRows_eq run).symm.trans emitted)
  exact fit

/-- The chronological ordinary consumer and its three endpoint selectors at the exact padded height. -/
@[expose] def observationTables (source target : SailSnapshot) (rows : List RoutedEvent) (data : ProverData SP1Field)
    (fit : rows.length + demandPadding rows.length ≤ UInt64.size) : List (Table SP1Field) :=
  let input := terminalInput (history (startFor (p := SP1Prime) source) rows).2
  paddedTable source rows (demandPadding rows.length) data fit ::
    observationTerminalTables (Mode.of source target) input data

private noncomputable def ordinaryTables (data : ProverData SP1Field) : List (Table SP1Field) :=
  observationTables source.sail target.sail (ordinaryRows run) data (ordinaryFits run)

private theorem ordinary_valid (data : ProverData SP1Field) :
    ∀ t ∈ ordinaryTables run data, t.Constraints ∧ t.Guarantees := by
  obtain ⟨rs, emitted, _, _, _, cc, cg, terms, _⟩ := admissibleExecution_observationWitness run data
  obtain rfl := Option.some.inj ((ordinaryRows_eq run).symm.trans emitted)
  intro t used
  rcases List.mem_cons.mp used with rfl | mem
  · exact ⟨cc,cg⟩
  · exact terms _ mem

variable (data : ProverData SP1Field)

/-- The canonical physical table selected at every bank and observation position. -/
noncomputable def table : Index → Table SP1Field
  | .bank d i => builtBank run d data i
  | .observation i => (ordinaryTables run data)[i.val]'i.isLt

/-- Compile a commitment bank and its terminal from its recorded calls. -/
private def bank? (d : Bool) (source target : ExecutionSnapshot) (events : List ExecutionEvent) (data : ProverData SP1Field) :
    Option (HostCommitBank.Index → Table SP1Field) :=
  match CommitBanks.rows? d 0 (source.host.bank d) (CommitBanks.calls d events) with
  | none => none
  | some rs => if fits : ∀ slot : Fin 8, demandHeight (CommitBanks.lane slot rs).length ≤ UInt64.size then
      some (CommitBanks.bankTable d rs (lastState d events target) data fits)
    else none

/-- Compile all 22 commitment and ordinary-observation slots from native finite inputs. -/
def tables? (source target : ExecutionSnapshot) (events : List ExecutionEvent) (ordinary : List RoutedEvent)
    (data : ProverData SP1Field) : Option (Index → Table SP1Field) := do
  let publicBank ← bank? false source target events data
  let deferredBank ← bank? true source target events data
  if fits : ordinary.length + demandPadding ordinary.length ≤ UInt64.size then
    let obs := observationTables source.sail target.sail ordinary data fits
    return fun k => match k with
      | .bank false i => publicBank i
      | .bank true i => deferredBank i
      | .observation i => obs[i.val]'i.isLt
  else none

/-- The finite instruction inputs and call tape produce exactly the 22 tables held
by the installed mixed witness. -/
theorem tables?_of_execution {ordinary : List RoutedEvent}
    (routed : routeObservations? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some ordinary) :
    tables? source target events ordinary data = some (table run data) := by
  cases Option.some.inj ((ordinaryRows_eq run).symm.trans routed)
  have banks (d : Bool) : bank? d source target events data = some (builtBank run d data) := by
    simp only [bank?,bankRows_eq run d,dite_eq_left (bankLaneFits run d),builtBank]
  simp only [tables?,banks,Bind.bind,Option.bind_some,dite_eq_left (ordinaryFits run),Option.pure_def,
    Option.some.injEq]
  funext k
  cases k with
  | bank d i => cases d <;> rfl
  | observation i => rfl

/-- The ordinary-observation consumer pads the actual ordinary subsequence at its own demand height. -/
theorem observation_height : (table run data (.observation 0)).length = demandHeight (events.countP ExecutionEvent.isOrdinary) := by
  obtain ⟨rows,observed,count,_⟩ := admissibleExecution_routeObservations run
  obtain rfl := Option.some.inj ((ordinaryRows_eq run).symm.trans observed)
  exact (show (table run data (.observation 0)).length =
      (SP1Clean.OrdinaryObservation.paddedInputs (p := SP1Prime) source.sail (ordinaryRows run) _).length from List.length_map ..).trans
    ((SP1Clean.OrdinaryObservation.paddedInputs_length ..).trans ((add_demandPadding _).trans (congrArg demandHeight count)))

/-- A historical commitment slot is the canonical lane table for this execution. -/
theorem bank_lane (d : Bool) (slot : Fin 8) :
    table run data (.bank d (some slot)) =
      CommitBanks.laneTable d slot (bankRows run d) data (bankLaneFits run d slot) := by rfl

/-- Each scheduled commitment row carries one state input and one output. The
terminal has its own pair, even for a bank with no calls. -/
theorem bank_state_count (d : Bool) (i : HostCommitBank.Index) :
    ((table run data (.bank d i)).interactionsWith (HostCommitChip.stateChannel d).toRaw).length =
      match i with
      | none => 2
      | some slot => 2 * demandHeight (CommitBanks.lane slot (bankRows run d)).length :=
  CommitBanks.bank_state_count d (bankRows run d) (lastState d events target) data (bankLaneFits run d) i

/-- Width accounting for each commit lane uses its own padded chronological inputs. -/
theorem lane_height (d : Bool) (slot : Fin 8) :
    (table run data (.bank d (some slot))).length = demandHeight (CommitBanks.lane slot (bankRows run d)).length :=
  (List.length_map ..).trans (guardedRows_length ..)

/-- The bank and observation terminals take at most one row. Each lane and the
ordinary observation trace are padded separately, using the same public event limit. -/
@[expose] def heightBound (count : ℕ) : Index → ℕ
  | .bank _ (some _) | .observation 0 => demandHeight count
  | _ => 1

theorem length_le (k : Index) {count : ℕ} (within : events.length ≤ count) :
    (table run data k).length ≤ heightBound count k := by
  cases k with
  | bank d lane =>
    cases lane with
    | none => exact le_refl 1
    | some i =>
      refine (lane_height run data d i).trans_le (demandHeight_mono ?_)
      have count := (CommitBanks.rows_origins (bankRows_eq run d)).length_eq
      exact (List.length_filterMap_le ..).trans (count.le.trans ((List.length_filterMap_le ..).trans within))
  | observation i =>
    have one (mode : Mode)
        (input : Option (SP1Clean.OrdinaryObservation.TerminalInputs SP1Field)) :
        (observationTerminalTable mode input data).length ≤ 1 := by
      cases input
      · exact Nat.zero_le _
      · exact le_rfl
    fin_cases i
    · exact (observation_height run data).trans_le (demandHeight_mono ((List.countP_le_length ..).trans within))
    all_goals exact one _ _

theorem registered (id : Index) : (table run data id).component = component id := by
  cases id with
  | bank d i => exact CommitBanks.bankTable_component ..
  | observation i =>
    fin_cases i <;> rfl

theorem valid (id : Index) : (table run data id).Constraints ∧ (table run data id).Guarantees := by
  cases id with
  | bank d i => cases i with
    | none => exact CommitBanks.terminalTable_valid _ _ _ (bankFacts run d).2.2
    | some slot =>
      exact CommitBanks.laneTable_valid d slot _ data
        (bankLaneFits run d slot) (bankFacts run d).1
  | observation i => exact ordinary_valid run data _ (List.getElem_mem i.isLt)

/-- Both mutable bank channels close against the full incoming and outgoing host snapshots
on the actual physical commitment tables. -/
theorem bank_state_balanced (d : Bool) :
    LogUpBalanced ([(HostCommitChip.stateChannel d).pushedValue (HostCommitBoundary.start (HostCommitEnsemble.sourceValues d source.host)),
      (HostCommitChip.stateChannel d).pulledValue (HostCommitBoundary.final (HostCommitEnsemble.sourceValues d target.host))] ++
      HostCommitBank.indices.flatMap (fun i => (table run data (.bank d i)).interactionsWith (HostCommitChip.stateChannel d).toRaw)) := by
  obtain ⟨rs, emitted, _, _, _, chain⟩ := CommitBanks.of_execution run d
  obtain rfl := Option.some.inj ((bankRows_eq run d).symm.trans emitted)
  exact CommitBanks.state_balanced d (bankRows run d) _ (lastState d events target) data
    (bankLaneFits run d) chain

/-- The four generated observation slots carry exactly the chronological consumer and
the three terminal tables selected by the semantic source and target. -/
theorem observation_tables {rows : List RoutedEvent}
    (emitted : routeObservations? (policy SP1Prime image) image.program (fun _ => 0) source.realize events = some rows)
    (fit : rows.length + demandPadding rows.length ≤ UInt64.size) :
    (List.finRange 4).map (fun i => table run data (.observation i)) =
      paddedTable source.sail rows (demandPadding rows.length) data fit ::
        observationTerminalTables (Mode.of source.sail target.sail)
          (terminalInput (history (startFor (p := SP1Prime) source.sail) rows).2) data := by
  obtain rfl := Option.some.inj ((ordinaryRows_eq run).symm.trans emitted)
  rfl

end SP1Clean.Export.WriteMixedHostTables
