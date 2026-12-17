module

public import SP1Clean.Proofs.Completeness.MixedStateCuts
public import SP1Clean.Proofs.Completeness.ProgramOperandEncoding
public import SP1Clean.Soundness.SystemStateRows
public import SP1Clean.FormalModel.ShardHeader
import ToClean.Air.MessageFilter

/-! # Signed CPU State balance of the chronological mixed tape -/

public section

namespace SP1Clean.TraceGen.MixedStateBalance
open Circuit Air.Flat Channels Semantics Machine Soundness FormalModel.Shard

/-- Materialize the two native CPU State handoffs of one active instruction or normalization. -/
@[expose] def pair (e : StateRecord × StateRecord) : List (Interaction SP1Field) :=
  (statePairInteractions 1 (e.1.toMessage,e.2.toMessage)).map TypedInteraction.raw

private def weight (s : StateRecord) (msg : Array SP1Field) : SP1Field :=
  if (Channels.stateChannel.pushedIfValue 1 s.toMessage).msg = msg then 1 else 0

private theorem signed_pair (a b : StateRecord) (msg : Array SP1Field) :
    balanceOf (pair (a,b)) msg = weight b msg - weight a msg := by
  simp only [pair,statePairInteractions,List.map_cons,List.map_nil,TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw,balanceOf_cons,show balanceOf ([] : List (Interaction SP1Field)) msg = 0 from rfl,
    add_zero,weight,Channel.pulledIfValue,Channel.pushedIfValue,Interaction.signedMult]
  split <;> split <;> simp_all

private theorem chain_sum (a b : StateRecord) (edges : List (StateRecord × StateRecord))
    (valid : LookupAccessList.IsHandoffChain a edges b) (msg : Array SP1Field) :
    balanceOf (edges.flatMap pair) msg = weight b msg - weight a msg := by
  induction edges generalizing a with
  | nil => change a = b at valid; rw [valid,sub_self]; rfl
  | cons e es ih =>
    rcases e with ⟨fromRow,toRow⟩
    obtain ⟨rfl,tail⟩ := valid
    rw [List.flatMap_cons,balanceOf_append,signed_pair,ih toRow tail]
    abel

/-- Both verifier records, in their exact split over the release field, identify the
two endpoints used by the chronological mixed execution. -/
theorem boundary {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (execution : AdmissibleExecution limits SP1Prime image source target events)
    (statement : CommitmentStatement) :
    let h := SP1StateBoundary.ofExecution (p := SP1Prime) source target statement
    initialBoundaryStateMessage h = (StateRecord.canonical source.clock source.pc.toNat).toMessage ∧
      finalBoundaryStateMessage h = (StateRecord.canonical target.clock target.pc.toNat).toMessage := by
  intro h
  have endTime := execution.2.2.2.2.2.1
  have startTime : source.clock < 2^48 := execution.1.1.2.2.1
  obtain ⟨a,b,c,d,e⟩ := SP1StateBoundary.ofExecution_source (p := SP1Prime) source target statement startTime
  obtain ⟨⟨f,g⟩,j,k,l⟩ := SP1StateBoundary.ofExecution_target (p := SP1Prime) source target statement endTime
  constructor
  · unfold initialBoundaryStateMessage StateRecord.toMessage
    rw [StateMsg.mk.injEq]
    refine ⟨a,b,?_,?_,?_⟩
    all_goals first | rw [← InstructionEvent.packed_word] at c; exact c |
      rw [← InstructionEvent.packed_word] at d; exact d | rw [← InstructionEvent.packed_word] at e; exact e
  · unfold finalBoundaryStateMessage StateRecord.toMessage
    rw [StateMsg.mk.injEq]
    refine ⟨f,g,?_,?_,?_⟩
    all_goals first | rw [← InstructionEvent.packed_word] at j; exact j |
      rw [← InstructionEvent.packed_word] at k; exact k | rw [← InstructionEvent.packed_word] at l; exact l

/-- The canonical verifier pair cancels the mixed ordinary, ECALL and normalization
chain at every five-field payload. -/
theorem chronological {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (execution : AdmissibleExecution limits SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (statement : CommitmentStatement) :
    let h := SP1StateBoundary.ofExecution (p := SP1Prime) source target statement
    LogUpBalanced ((statePairInteractions 1 (finalBoundaryStateMessage h,initialBoundaryStateMessage h)).map TypedInteraction.raw ++
      (rows.flatMap MixedCompiledRow.stateEdges).flatMap pair) := by
  intro h msg
  have endpoints := boundary execution statement
  rw [endpoints.1,endpoints.2]
  change balanceOf (pair (StateRecord.canonical target.clock target.pc.toNat, StateRecord.canonical source.clock source.pc.toNat) ++ _) msg = 0
  rw [balanceOf_append,signed_pair,chain_sum _ _ _ (mixed_state_chain execution routed)]
  abel

end SP1Clean.TraceGen.MixedStateBalance
