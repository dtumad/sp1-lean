module

public import SP1Clean.Proofs.Operations.WriteQuietOpening
public import ToClean.Air.GuardedDemandTable
public import ToClean.Circuit.EmittedInteraction

/-! # The physical table of read-only quiet openings

Each enabled row makes one snapshot request, one gap request, and one counted supply.
Padding retains those three ledger occurrences at zero weight.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The full-width messages paid by an active opening, before scaling by physical activity. -/
@[expose] def rowLedger (memory : ByteMemory) (r : Inputs (ZMod p)) : List (Interaction (ZMod p)) :=
  [(source memory).channel.pulledValue ⟨r.1.source,1⟩,OrderedMemoryGap.channel.pulledValue (r.1.previous,r.1.current),
    versionChannel.pushedIfValue r.2 r.1.version]

omit [Fact (2^17 < p)] in
private theorem eval_version (env : Environment (ZMod p)) (r : Var QuietRange.Inputs (ZMod p)) :
    ProvableStruct.Clean.eval env r.version = (ProvableStruct.Clean.eval env r).version := by
  simp [QuietRange.Inputs.version,circuit_norm]
  ext i hi
  rw [← ProvableType.Clean.getElem_eval_fields env (0 : Vector (Expression (ZMod p)) 3) i hi]
  simp [circuit_norm]

/-- The three complete signed messages evaluated on any raw input. -/
theorem row_values (memory : ByteMemory) (r : Var Inputs (ZMod p)) (n : ℕ)
    (env : Environment (ZMod p)) (channel : RawChannel (ZMod p)) :
    ((main memory r).operations n).interactionValuesWith channel env =
      (rowLedger memory (eval env r)).filter (fun i => i.channel = channel) := by
  rw [Operations.interactionValuesWith,Operations.interactionsWith,main_interactions]
  have mapped : ([((source memory).channel.pulled ⟨r.1.source,1⟩).toRaw,
      (OrderedMemoryGap.channel.pulled (r.1.previous,r.1.current)).toRaw,(versionChannel.emitted r.2 r.1.version).toRaw].map
      (fun a => a.eval env)) = rowLedger memory (eval env r) := by
    simp only [rowLedger,List.map_cons,List.map_nil,Channel.eval_pulled,Channel.eval_emitted]
    simp only [eval_version,circuit_norm]
  rw [← mapped,List.filter_map]
  rfl

/-- Prepare a physical power-of-two demand table using the registered generator's row layout. -/
@[expose] def table (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p))
    (height : WitnessGeneration.demandHeight rows.length ≤ UInt64.size) : Table (ZMod p) :=
  Table.ofInputs (component memory) (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le height) (fun _ => trivial)

/-- Every physical row is checked when built from the authenticated snapshot and clipped gap.
The normal guarded builder supplies the zero-activity rows itself. -/
theorem table_valid (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height)
    (valid : ∀ r ∈ rows, (source memory).Spec r.1.source ∧ QuietRange.Spec r.1 ∧
      Word.isU64 r.1.previous ∧ Word.isU64 r.1.current) :
    (table memory rows data height).Constraints ∧ (table memory rows data height).Guarantees :=
  Table.ofInputs_valid _ _ _ _ _ (WitnessGeneration.guardedRows_all _ valid)

/-- All evaluated ledgers of the actual padded table, including repeated rows and zero occurrences. -/
theorem table_ledger (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height)
    (channel : RawChannel (ZMod p)) :
    (table memory rows data height).interactionsWith channel =
      (WitnessGeneration.guardedRows rows).flatMap fun (r : RowInput (ZMod p)) =>
        ((rowLedger memory r.1).filter (fun i => i.channel = channel)).map
          (fun i => {i with mult := r.2 * i.mult}) := by
  apply Table.ofInputs_ledger
  intro env
  rw [Operations.interactionValuesWith, Component.interactionsWith_eq]
  change ((Guarded.main (circuit memory) (guardSupported memory)
    (varFromOffset RowInput 0)).operations (size RowInput)).interactionValuesWith channel env = _
  rw [Guarded.main_interactionValuesWith]
  change (((main memory _).operations _).interactionValuesWith channel env).map _ = _
  rw [row_values]
  have left (vars : Var RowInput (ZMod p)) : eval env vars.1 = (eval env vars).1 := by simp only [circuit_norm]
  have row : (component memory).rowInput env = valueFromOffset RowInput 0 env := rfl
  simp only [left,Guarded.eval_activity,eval_varFromOffset_valueFromOffset,row]

end SP1Clean.WriteProbe.QuietOpening
