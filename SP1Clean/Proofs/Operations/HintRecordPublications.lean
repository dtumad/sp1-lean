module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Proofs.Operations.WriteAllocation
public import SP1Clean.Proofs.Operations.WriteAllocationWords
public import SP1Clean.Proofs.Operations.HintQueueSnapshot
public import ToClean.Circuit.EmittedInteraction

/-! # Physical immutable-record consumers and dynamic publications

The snapshot metadata and word gates are Boolean. Each fresh node and each fresh word
publishes its typed payload at the original activity times the stored reader count.
-/

public section

open Clean hiding Step

namespace SP1Clean.HintRecordPublications
open Circuit Air.Flat Semantics HintQueue HostHintQueue
open WriteAllocation

/-- Signed immutable metadata publication of a physical allocation step, including zero counts. -/
theorem node_row (env : Environment SP1Field) :
    let r := valueFromOffset (ProvablePair Step field) 0 env
    stepComponent.operations.interactionValuesWith nodeChannel.toRaw env =
      [nodeChannel.pushedIfValue (r.2 * r.1.readers) r.1.node.node] := by
  let I := ProvablePair Step field
  let input := varFromOffset I (F := SP1Field) 0
  rw [Operations.interactionValuesWith, Component.interactionsWith_eq]
  change ((Guarded.main stepCircuit stepSupported input).operations (size I)).interactionValuesWith _ env = _
  rw [Guarded.main_interactionValuesWith]
  change (((stepMain input.1).operations (size I)).interactionValuesWith _ env).map _ = _
  have raw : ((stepMain input.1).operations (size I)).interactionsWith nodeChannel.toRaw =
      [(nodeChannel.emitted input.1.readers input.1.node.node).toRaw] := by
    rw [step_ledger _ _ _ (by simp [nodeChannel, Channels.byteChannel, circuit_norm])]
    simp [cursorChannel, WriteEffects.recordChannel, nodeChannel, contentsChannel, circuit_norm]
  rw [Operations.interactionValuesWith,raw]
  have cells : eval env input = valueFromOffset I 0 env := eval_varFromOffset_valueFromOffset ..
  rw [← cells]
  have msg (r : Var I SP1Field) : eval env r.1.node.node = (eval env r).1.node.node := by simp only [I,circuit_norm]
  have count (r : Var I SP1Field) : env r.1.readers = (eval env r).1.readers := by simp only [I,circuit_norm]
  simp only [List.map_cons,List.map_nil,Channel.eval_emitted,Channel.pushedIfValue,Guarded.eval_activity,msg,count]

/-- Signed immutable word publication, including the disabled padding rows. -/
theorem word_row (env : Environment SP1Field) :
    let r := valueFromOffset (ProvablePair Words.Row field) 0 env
    Words.wordComponent.operations.interactionValuesWith wordChannel.toRaw env =
      [wordChannel.pushedIfValue (r.2 * r.1.wordReads) r.1.word] := by
  let I := ProvablePair Words.Row field
  let input := varFromOffset I (F := SP1Field) 0
  rw [Operations.interactionValuesWith, Component.interactionsWith_eq]
  change ((Guarded.main Words.wordCircuit Words.wordSupported input).operations (size I)).interactionValuesWith _ env = _
  rw [Guarded.main_interactionValuesWith]
  change (((Words.wordMain input.1).operations (size I)).interactionValuesWith _ env).map _ = _
  have raw : ((Words.wordMain input.1).operations (size I)).interactionsWith wordChannel.toRaw =
      [(wordChannel.emitted input.1.wordReads input.1.word).toRaw] := by
    rw [Operations.interactionsWith, Words.word_ledger]
    simp [Words.cursorChannel, WriteEffects.blockChannel, wordChannel, circuit_norm]
  rw [Operations.interactionValuesWith,raw]
  have cells : eval env input = valueFromOffset I 0 env := eval_varFromOffset_valueFromOffset ..
  rw [← cells]
  have msg (r : Var I SP1Field) : eval env r.1.word = (eval env r).1.word := by
    rcases r with ⟨⟨⟨_,_,_⟩,_,_,_,⟨_,_⟩,_,_⟩,_⟩
    simp [I,Words.Row.word,Words.Payload.last,Words.Payload.more,Word.ofBytes,circuit_norm]
  have count (r : Var I SP1Field) : env r.1.wordReads = (eval env r).1.wordReads := by simp only [I,circuit_norm]
  simp only [List.map_cons,List.map_nil,Channel.eval_emitted,Channel.pushedIfValue,Guarded.eval_activity,msg,count]

private theorem boolean_check (env : Environment SP1Field) (x : Expression SP1Field) (h : env (x * (x - 1)) = 0) : IsBool (env x) := by
  apply IsBool.iff_mul_sub_one.mpr
  simpa only [eval_mul,eval_sub,Expression.eval] using h

/-- Raw snapshot constraints force every immutable-record interaction to be a unit pull or inactive. -/
theorem snapshot_pulls (hints : List Bytes) (ch : RawChannel SP1Field)
    (which : ch = nodeChannel.toRaw ∨ ch = wordChannel.toRaw) (env : Environment SP1Field)
    (checked : (HostHintSnapshot.component hints).operations.ConstraintsHold env) :
    ∀ i ∈ (HostHintSnapshot.component hints).operations.interactionValuesWith ch env, ¬i.Push := by
  let input := varFromOffset HostHintSnapshot.Inputs (F := SP1Field) 0
  have checks := (Component.constraintsHold_iff env).mp checked
  change ((HostHintSnapshot.main hints input).operations (size HostHintSnapshot.Inputs)).ConstraintsHold env at checks
  simp only [HostHintSnapshot.main,circuit_norm] at checks
  have first := boolean_check env input.1.first (checks _ (Or.inr (Or.inr (Or.inl rfl))))
  have live := boolean_check env input.1.active (checks _ (Or.inr (Or.inr (Or.inr rfl))))
  intro i mem
  rw [Operations.interactionValuesWith, Component.interactionsWith_eq] at mem
  change i ∈ (((HostHintSnapshot.main hints input).operations (size HostHintSnapshot.Inputs)).interactionsWith ch).map _ at mem
  rcases which with rfl | rfl
  · have raw : ((HostHintSnapshot.main hints input).operations (size HostHintSnapshot.Inputs)).interactionsWith nodeChannel.toRaw =
        [(nodeChannel.pulledIf input.1.first (input.1.node input.2.1)).toRaw] := by
      rw [Operations.interactionsWith, HostHintSnapshot.ledger]
      simp [HostHintSnapshot.channel,nodeChannel,wordChannel,Channel.toRaw,circuit_norm]
    rw [raw] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply Interaction.not_push_iff.mpr
    exact first.imp_right (fun h => ⟨rfl,h⟩)
  · have raw : ((HostHintSnapshot.main hints input).operations (size HostHintSnapshot.Inputs)).interactionsWith wordChannel.toRaw =
        [(wordChannel.pulledIf input.1.active (input.1.word input.2.1)).toRaw] := by
      rw [Operations.interactionsWith, HostHintSnapshot.ledger]
      simp [HostHintSnapshot.channel,nodeChannel,wordChannel,Channel.toRaw,circuit_norm]
    rw [raw] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply Interaction.not_push_iff.mpr
    exact live.imp_right (fun h => ⟨rfl,h⟩)
/-- An active allocation node has the full prepend specification once its original Byte lookups are funded. -/
theorem valid_step (env : Environment SP1Field)
    (checked : (stepComponent (p := SP1Prime)).operations.ConstraintsHold env)
    (bytes : stepComponent.operations.ChannelGuarantees Channels.byteChannel.toRaw env) :
    let r := valueFromOffset (ProvablePair Step field) 0 env
    r.2 = 1 → r.1.Valid := by
  let I := ProvablePair Step field
  let input := varFromOffset I (F := SP1Field) 0
  let g := Guarded.circuit (stepCircuit (p := SP1Prime)) stepSupported
  have facts : IsBool (eval env input).2 ∧ ((eval env input).2 = 1 → (eval env input).1.Valid) := by
    apply (g.spec_of_constraintsHold (size I) env input (fun _ => trivial) ((Component.constraintsHold_iff _).mp checked) ?_).1
    rw [Operations.guarantees_iff _ _ _ (g.in_channels_or_guarantees_full input _ env)]
    intro ch member
    have known : ch = Channels.byteChannel.toRaw ∨ ch = cursorChannel.toRaw ∨ ch = WriteEffects.recordChannel.toRaw := by
      simpa [g,stepCircuit,stepElaborated,HintNodeAllocate.circuit,HintNodeAllocate.elaborated,AddrAddOperation.circuit,AddressOrder.circuit,
        AddressOrder.elaborated,AddressSum.circuit,AddressSum.elaborated,circuit_norm,or_left_comm,or_comm,or_assoc] using member
    rcases known with rfl | rfl | rfl
    · exact (Component.channelGuarantees_iff _ _).mp bytes
    · exact Operations.channelGuarantees_of_trivial _ (by simp [cursorChannel,Channel.toRaw]) _ _
    · exact Operations.channelGuarantees_of_trivial _ (by simp [WriteEffects.recordChannel,Channel.toRaw]) _ _
  simpa only [input,eval_varFromOffset_valueFromOffset] using facts.2

end SP1Clean.HintRecordPublications
