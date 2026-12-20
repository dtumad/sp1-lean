module

public import SP1Clean.Proofs.Completeness.MixedCommitLedger
import SP1Clean.Soundness.HostCallReceivers
import ToClean.Air.GuardedLedger

/-! # Physical declaration reads of the sixteen commitment lanes

Each guarded lane emits one declaration occurrence per padded row. The sum on a given
message agrees with one pull for each actual call, including repeated writes to the same slot.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.CommitBanks

open Circuit Air.Flat Machine Semantics Soundness HostCommitChip WitnessGeneration

/-- The immutable statement entry requested by an active bank input. -/
@[expose] def declaration (d : Bool) (slot : Fin 8) (input : Inputs SP1Field) : CommitmentDeclaration.Row SP1Field :=
  ⟨if d then 1 else 0, slot.val, input.call.arg2, 1⟩

/-- Every row emits its full declaration payload at its physical activity. -/
theorem lane_declarations (d : Bool) (slot : Fin 8) (rows : List Entry) (data : ProverData SP1Field) (fit) :
    (laneTable d slot rows data fit).interactionsWith CommitmentDeclaration.channel.toRaw =
      (guardedRows (lane slot rows)).map (fun r => CommitmentDeclaration.channel.pulledIfValue r.2 (declaration d slot r.1)) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger
  intro env
  have argument := HostCallReceivers.commit_message (p := SP1Prime) d slot env
  change Eval.eval env (varFromOffset (F := SP1Field) RowInput 0).1.call = _ at argument
  have value : Eval.eval env (varFromOffset (F := SP1Field) RowInput 0).1.call.arg2 =
      (valueFromOffset RowInput 0 env).1.call.arg2 := by
    rw [← argument]
    simp only [circuit_norm]
  simp only [Operations.interactionValuesWith, Component.interactionsWith_eq, Component.rowOperations]
  change (((circuit d slot).main (varFromOffset (F := SP1Field) RowInput 0)).operations (size RowInput)).interactionValuesWith CommitmentDeclaration.channel.toRaw env = _
  rw [guarded_declaration_values]
  rw [Guarded.eval_activity, eval_varFromOffset_valueFromOffset]
  simp only [circuit_norm] at value
  simp only [CommitmentDeclaration.request, declaration, circuit_norm, value]
  rfl

/-- Active declaration requests in physical lane order, keeping every repeated read. -/
@[expose] def bankRequests (d : Bool) (rows : List Entry) : List (CommitmentDeclaration.Row SP1Field) :=
  (List.finRange 8).flatMap fun slot => (lane slot rows).map (declaration d slot)

/-- Number of declaration sites over the eight physical table heights. -/
@[expose] def declarationSites (rows : List Entry) : ℕ :=
  ((List.finRange 8).map fun slot => demandHeight (lane slot rows).length).sum

/-- Selecting the eight lanes partitions the bank's chronological inputs, including repeated writes. -/
theorem lane_lengths_sum (rows : List Entry) :
    ((List.finRange 8).map fun slot => (lane slot rows).length).sum = rows.length := by
  induction rows with
  | nil => simp [lane]
  | cons entry rows ih =>
    have each (slot : Fin 8) : (lane slot (entry :: rows)).length =
        (if entry.1 = slot then 1 else 0) + (lane slot rows).length := by
      by_cases same : entry.1 = slot <;> simp [lane,same,Nat.add_comm]
    have one (key : Fin 8) : ((List.finRange 8).map (fun slot => if key = slot then 1 else 0)).sum = 1 := by
      fin_cases key <;> decide
    simp only [each,List.sum_map_add,one,ih,List.length_cons,Nat.add_comm 1]

/-- Independent demand padding at each lane costs at most twice the total number of bank inputs. -/
theorem declarationSites_le_twice (rows : List Entry) : declarationSites rows ≤ 2 * rows.length := by
  have bound := List.sum_le_sum (l := List.finRange 8) (fun slot _ => (demandHeight_bounds (lane slot rows).length).2)
  simpa only [declarationSites,List.sum_map_mul_left,lane_lengths_sum] using bound

/-- The two banks share the same ECALL clock budget, with each call charged to its selected bank. -/
theorem calls_ticks (events : List ExecutionEvent) :
    264 * ((calls false events).length + (calls true events).length) ≤ (events.map ExecutionEvent.duration).sum := by
  induction events with
  | nil => decide
  | cons event rest ih =>
    cases event with
    | ordinary =>
      change 264 * ((calls false rest).length + (calls true rest).length) ≤ 8 + (rest.map ExecutionEvent.duration).sum
      omega
    | syscall c =>
      have distinct : (bankKind false).code ≠ (bankKind true).code := by decide
      by_cases primary : c.rawCode = (bankKind false).code <;> by_cases deferred : c.rawCode = (bankKind true).code
      · exact (distinct (primary.symm.trans deferred)).elim
      all_goals
        simp only [calls,List.filterMap_cons,select,primary,deferred,distinct,Ne.symm distinct,↓reduceIte,List.length_cons,List.map_cons,
          List.sum_cons,ExecutionEvent.duration_syscall] at ih ⊢
        omega

/-- The signed ledger of the original lane tables at their generated heights. -/
@[expose] noncomputable def declarationLedger (d : Bool) (rows : List Entry) (data : ProverData SP1Field)
    (fits : ∀ slot, demandHeight (lane slot rows).length ≤ UInt64.size) : List (Interaction SP1Field) :=
  (List.finRange 8).flatMap fun slot => (laneTable d slot rows data (fits slot)).interactionsWith CommitmentDeclaration.channel.toRaw

theorem declarationLedger_length (d : Bool) (rows : List Entry) (data : ProverData SP1Field) (fits) :
    (declarationLedger d rows data fits).length = declarationSites rows := by
  simp only [declarationLedger, declarationSites, List.length_flatMap,
    lane_declarations, List.length_map, guardedRows_length]

/-- Zero-activity rows contribute their physical site and zero signed multiplicity. -/
theorem declarationLedger_sum (d : Bool) (rows : List Entry) (data : ProverData SP1Field) (fits) (msg : Array SP1Field) :
    balanceOf (declarationLedger d rows data fits) msg = balanceOf ((bankRequests d rows).map CommitmentDeclaration.channel.pulledValue) msg := by
  unfold declarationLedger bankRequests
  rw [List.map_flatMap]
  generalize List.finRange 8 = slots
  induction slots with
  | nil => rfl
  | cons slot slots ih =>
    simp only [List.flatMap_cons, balanceOf_append, ih]
    rw [lane_declarations, WitnessGeneration.guarded_pull_sum]

/-- The public event limit bounds each rounded lane height independently of the argument values. -/
theorem declarationSites_le (rows : List Entry) (count : rows.length ≤ 2^21) :
    declarationSites rows ≤ 8 * 2^21 := by
  have each (slot : Fin 8) : demandHeight (lane slot rows).length ≤ 2^21 :=
    demandHeight_le_pow ((List.length_filterMap_le ..).trans count)
  have total := List.sum_le_sum (l := List.finRange 8) (f := fun slot => demandHeight (lane slot rows).length)
    (g := fun _ => 2^21) (fun slot _ => each slot)
  simpa only [declarationSites, List.map_const', List.length_finRange, List.sum_replicate_nat] using total

end SP1Clean.TraceGen.CommitBanks
