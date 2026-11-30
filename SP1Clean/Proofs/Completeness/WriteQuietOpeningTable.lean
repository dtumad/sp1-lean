import SP1Clean.Proofs.Operations.WriteQuietOpening
import ToClean.Air.GuardedDemandTable
import ToClean.Circuit.InteractionRecovery

/-! # The physical table of read-only quiet openings

Each enabled row makes one snapshot request, one gap request, and one counted supply.
Padding retains those three ledger occurrences at zero weight.
-/

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The full-width messages paid by an active opening, before scaling by physical activity. -/
def privateLedger (memory : ByteMemory) (r : Inputs (ZMod p)) : List (Interaction (ZMod p)) :=
  [(source memory).channel.pulledValue ⟨r.1.source,1⟩,OrderedMemoryGap.channel.pulledValue (r.1.previous,r.1.current),
    versionChannel.emittedValue r.2 r.1.version]

omit [Fact (2^17 < p)] in
private theorem eval_version (env : Environment (ZMod p)) (r : Var QuietRange.Inputs (ZMod p)) :
    ProvableStruct.eval env r.version = (ProvableStruct.eval env r).version := by
  simp [QuietRange.Inputs.version,circuit_norm]
  ext i hi
  rw [← ProvableType.getElem_eval_fields env (0 : Vector (Expression (ZMod p)) 3) i hi]
  simp [circuit_norm]

/-- Only Byte arithmetic is internal. Every other registered channel sees exactly its
original occurrences, with the full fixed word, rank pair or counted version. -/
theorem private_values (memory : ByteMemory) (r : Var Inputs (ZMod p)) (n : ℕ)
    (env : Environment (ZMod p)) (channel : RawChannel (ZMod p)) (other : channel ≠ Channels.byteChannel.toRaw) :
    ((main memory r).operations n).interactionValuesWith channel env =
      (privateLedger memory (eval env r)).filter (fun i => i.channel = channel) := by
  have off : channel ∉ (QuietRange.circuit (p := p)).base.channels := by
    rw [range_channels]
    simp [other]
  have empty := InteractionRecovery.interactionsWith_main_eq_nil QuietRange.circuit.base channel r.1 n off
  change (((QuietRange.main r.1).operations n).interactions.filter (fun a => a.channel = channel)) = [] at empty
  let aux : List (AbstractInteraction (ZMod p)) :=
    [((source memory).channel.pulled ⟨r.1.source,1⟩).toRaw,
      (OrderedMemoryGap.channel.pulled (r.1.previous,r.1.current)).toRaw,(versionChannel.emitted r.2 r.1.version).toRaw]
  have projected : ((main memory r).operations n).interactionsWith channel = aux.filter (fun a => a.channel = channel) := by
    rw [Operations.interactionsWith,main_interactions,List.filter_append,List.filter_append,empty,List.append_nil]
    exact (List.filter_append ..).symm
  rw [Operations.interactionValuesWith,projected]
  have mapped : aux.map (fun a => a.eval env) = privateLedger memory (eval env r) := by
    simp only [aux,privateLedger,List.map_cons,List.map_nil,Channel.eval_pulled,Channel.eval_emitted]
    simp only [eval_version,circuit_norm]
  rw [← mapped,List.filter_map]
  rfl

/-- Prepare a physical power-of-two demand table using the registered generator's row layout. -/
def table (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p))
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

/-- All non-Byte ledgers of the actual padded table, including repeated rows and zero occurrences. -/
theorem table_private (memory : ByteMemory) (rows : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height)
    (channel : RawChannel (ZMod p)) (other : channel ≠ Channels.byteChannel.toRaw) :
    (table memory rows data height).interactionsWith channel =
      (WitnessGeneration.guardedRows rows).flatMap fun (r : RowInput (ZMod p)) =>
        ((privateLedger memory r.1).filter (fun i => i.channel = channel)).map
          (fun i => {i with mult := r.2 * i.mult}) := by
  apply Table.ofInputs_ledger
  intro env
  rw [Operations.interactionValuesWith, Component.interactionsWith_eq]
  change ((Guarded.main (circuit memory) (guardSupported memory)
    (varFromOffset RowInput 0)).operations (size RowInput)).interactionValuesWith channel env = _
  rw [Guarded.main_interactionValuesWith]
  change (((main memory _).operations _).interactionValuesWith channel env).map _ = _
  rw [private_values _ _ _ _ _ other]
  have left (vars : Var RowInput (ZMod p)) : eval env vars.1 = (eval env vars).1 := by simp only [circuit_norm]
  have row : (component memory).rowInput env = valueFromOffset RowInput 0 env := rfl
  simp only [left,Guarded.eval_activity,eval_varFromOffset_valueFromOffset,row]

end SP1Clean.WriteProbe.QuietOpening
