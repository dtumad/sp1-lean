module

public import SP1Clean.Proofs.Operations.WriteMetadataRows
public import SP1Clean.Proofs.Completeness.WriteEffectAssembly
public import SP1Clean.Proofs.Completeness.WriteAllocationSix
import ToClean.Air.GuardedLedger

/-! # All physical WRITE metadata reads

Hook dispatches read three metadata records. Each returned buffer reads its own length, including
zero-length buffers. Direct allocations and disabled padding retain their zero-weight occurrences.
-/

public section

open Clean hiding Table Step

namespace SP1Clean.WriteEffects.Witness.Metadata
open Circuit Air.Flat WitnessGeneration WriteAllocation

private def dispatchValues (r : Dispatch SP1Field × SP1Field) :=
  r.1.metadataReads.map (recordChannel.pulledIfValue (r.2 * r.1.flags.hook))

private def stepValues (r : Step SP1Field × SP1Field) :=
  [recordChannel.pulledIfValue (r.2 * (1-r.1.direct)) r.1.metadata]

/-- Active records demanded by a dispatcher or fresh allocation, in physical input order. -/
@[expose] def requests {Row : Type} (rows : List Row) (keys : Row → List (Record SP1Field)) (on : Row → SP1Field) : List (Record SP1Field) :=
  rows.flatMap fun r => if on r = 1 then keys r else []

/-- The exact active dispatch and returned-length packets funded by the fixed table. -/
@[expose] def records (entries : List Entry) : List (Record SP1Field) :=
  requests (inputs entries).dispatches Dispatch.metadataReads (fun r => r.flags.hook) ++
    requests (inputs entries).nodes (fun r => [r.metadata]) (fun r => 1-r.direct)

/-- Three gated records on every physical dispatch row. -/
private theorem dispatch_table (rows : List (Dispatch SP1Field)) (data : ProverData SP1Field) (fit) :
    (dispatchTable rows data fit).interactionsWith recordChannel.toRaw = (guardedRows rows).flatMap dispatchValues :=
  Table.ofInputs_ledger dispatchComponent (guardedRows rows) data ((guardedRows_length rows).trans_le fit)
    (fun _ => trivial) recordChannel.toRaw dispatchValues dispatch_metadata_at

/-- One gated returned-length record on every physical allocation step. -/
private theorem step_table (rows : List (Step SP1Field)) (data : ProverData SP1Field) (fit) :
    (stepTable rows data fit).interactionsWith recordChannel.toRaw = (guardedRows rows).flatMap stepValues :=
  Table.ofInputs_ledger stepComponent (guardedRows rows) data ((guardedRows_length rows).trans_le fit)
    (fun _ => trivial) recordChannel.toRaw stepValues step_metadata_at

private theorem pull_off (keys : List (Record SP1Field)) (msg : Array SP1Field) :
    balanceOf (keys.map (recordChannel.pulledIfValue 0)) msg = 0 := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,balanceOf_cons,ih,add_zero]
    simp [Channel.pulledIfValue,Interaction.signedMult]

private theorem request_sum {Row : Type} [Zero Row] (rows : List Row) (keys : Row → List (Record SP1Field)) (on : Row → SP1Field)
    (boolean : ∀ r ∈ rows, IsBool (on r)) (msg : Array SP1Field) :
    balanceOf ((guardedRows rows).flatMap (fun r => (keys r.1).map (recordChannel.pulledIfValue (r.2*on r.1)))) msg =
      balanceOf ((requests rows keys on).map recordChannel.pulledValue) msg := by
  rw [guardedRows_balanceOf _ _ _ (by simpa using pull_off (keys 0) msg)]
  simp only [one_mul,requests,List.map_flatMap]
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,balanceOf_append,balanceOf_append,ih (fun x used => boolean x (List.mem_cons_of_mem r used))]
    rcases boolean r List.mem_cons_self with off | live
    · simp only [off,zero_ne_one,↓reduceIte,List.map_nil,pull_off,show balanceOf ([] : List (Interaction SP1Field)) msg = 0 from rfl,zero_add]
    · simp only [live,↓reduceIte]
      rfl

/-- The two original physical tables debit precisely all funded records, regardless of how
many disabled real-route and padding sites occur. -/
theorem signed_clients (entries : List Entry) (valid : (inputs entries).Valid) (data : ProverData SP1Field) (df sf) (msg : Array SP1Field) :
    balanceOf ((dispatchTable (inputs entries).dispatches data df).interactionsWith recordChannel.toRaw ++
      (stepTable (inputs entries).nodes data sf).interactionsWith recordChannel.toRaw) msg =
      balanceOf ((records entries).map recordChannel.pulledValue) msg := by
  rw [dispatch_table,step_table,balanceOf_append,records,List.map_append,balanceOf_append]
  apply congrArg₂ (· + ·)
  · exact request_sum _ _ _ (fun r used => (valid.dispatches r used).allocation_gates.1) msg
  · apply request_sum _ (fun r : Step SP1Field => [r.metadata]) (fun r => 1-r.direct) _ msg
    intro r used
    rcases (valid.nodes r used).1 with h | h <;> simp [h,IsBool]

/-- Padding is counted by its real physical width in both clients. -/
theorem client_count (entries : List Entry) (data : ProverData SP1Field) (df sf) :
    (((dispatchTable (inputs entries).dispatches data df).interactionsWith recordChannel.toRaw) ++
      (stepTable (inputs entries).nodes data sf).interactionsWith recordChannel.toRaw).length =
      3 * demandHeight (inputs entries).dispatches.length + demandHeight (inputs entries).nodes.length := by
  rw [dispatch_table,step_table,List.length_append]
  have dispatches (xs : List (Dispatch SP1Field × SP1Field)) : (xs.flatMap dispatchValues).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [dispatchValues,Dispatch.metadataReads,ih,Nat.mul_succ]
  have steps (xs : List (Step SP1Field × SP1Field)) : (xs.flatMap stepValues).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [stepValues,ih]
  rw [dispatches,steps,guardedRows_length,guardedRows_length]

end SP1Clean.WriteEffects.Witness.Metadata
