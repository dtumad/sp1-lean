module

public import SP1Clean.Proofs.Operations.WriteGroup
public import SP1Clean.Proofs.Operations.WriteEffects
public import SP1Clean.Math.SP1Field

/-! # Physical guarded interfaces between sampled RAM words and placement octets -/

public section

open Clean

namespace SP1Clean.WriteEffects
open Circuit Air.Flat
open scoped Classical

/-- A guarded decoder consumes its actual full probe word. -/
theorem decoder_word_at (env : Environment SP1Field) :
    let r := valueFromOffset (ProvablePair WordRow field) 0 env
    (wordComponent (p := SP1Prime)).operations.interactionValuesWith WriteBuffer.wordChannel.toRaw env =
      [WriteBuffer.wordChannel.pulledIfValue r.2 r.1.read] := by
  let I := ProvablePair WordRow field
  let input := varFromOffset I (F := SP1Field) 0
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((Guarded.main wordCircuit wordGuardSupported input).operations (size I)).interactionValuesWith _ env =
    [WriteBuffer.wordChannel.pulledIfValue (valueFromOffset I 0 env).2 (valueFromOffset I 0 env).1.read]
  rw [Guarded.main_interactionValuesWith]
  change (((wordMain input.1).operations (size I)).interactionValuesWith _ env).map _ = _
  have raw : ((wordMain input.1).operations (size I)).interactionsWith WriteBuffer.wordChannel.toRaw =
      [(WriteBuffer.wordChannel.pulled input.1.read).toRaw] := by
    rw [Operations.interactionsWith,word_ledger]
    simp [WriteBuffer.wordChannel,octetsChannel,circuit_norm]
  have proj (i : Var I SP1Field) : eval env i.1.read = (eval env i).1.read := by simp only [I,circuit_norm]
  rw [Operations.interactionValuesWith,raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulled,Channel.pulledValue,Channel.pulledIfValue,mul_one,
    Guarded.eval_activity,proj,input,eval_varFromOffset_valueFromOffset]

/-- The literal event uses the physical bit cells even when its multiplicity is zero. -/
@[expose] def physicalOctets (env : Environment SP1Field) : Octets SP1Field :=
  let r := valueFromOffset (ProvablePair WordRow field) 0 env
  ⟨r.1.read.key,r.1.read.clock,(wordComponent (p := SP1Prime)).rowOutput env⟩

/-- The two signed occurrences see the same input and exactly the eight evaluated output lanes. -/
theorem decoder_octets_at (env : Environment SP1Field) :
    let r := valueFromOffset (ProvablePair WordRow field) 0 env
    (wordComponent (p := SP1Prime)).operations.interactionValuesWith octetsChannel.toRaw env =
      [octetsChannel.pushedIfValue r.2 (physicalOctets env)] := by
  let I := ProvablePair WordRow field
  let input := varFromOffset I (F := SP1Field) 0
  let bytes := WordOctets.circuit.output input.1.read.value (size I)
  let out : Var Octets SP1Field := ⟨input.1.read.key,input.1.read.clock,bytes⟩
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((Guarded.main wordCircuit wordGuardSupported input).operations (size I)).interactionValuesWith _ env = _
  rw [Guarded.main_interactionValuesWith]
  change (((wordMain input.1).operations (size I)).interactionValuesWith _ env).map _ = _
  have raw : ((wordMain input.1).operations (size I)).interactionsWith octetsChannel.toRaw = [(octetsChannel.pushed out).toRaw] := by
    rw [Operations.interactionsWith,word_ledger]
    simp [WriteBuffer.wordChannel,octetsChannel,circuit_norm,out,bytes]
  have output : (wordComponent (p := SP1Prime)).rowOutput env = eval env bytes := rfl
  have decodedInput : eval env input = valueFromOffset I 0 env := eval_varFromOffset_valueFromOffset I 0 env
  have proj : eval env out = physicalOctets env := by
    unfold physicalOctets
    rw [output,← decodedInput]
    simp only [out,I,circuit_norm]
  rw [Operations.interactionValuesWith,raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pushed,Channel.pushedValue,Channel.pushedIfValue,mul_one,
    Guarded.eval_activity,proj,input,eval_varFromOffset_valueFromOffset]
  rfl

/-- A physical placement consumes the complete word including unused lanes. -/
theorem group_octets_at (env : Environment SP1Field) :
    let r := valueFromOffset (ProvablePair Group field) 0 env
    (groupComponent (p := SP1Prime)).operations.interactionValuesWith octetsChannel.toRaw env =
      [octetsChannel.pulledIfValue r.2 r.1.octets] := by
  let I := ProvablePair Group field
  let input := varFromOffset I (F := SP1Field) 0
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((Guarded.main groupCircuit groupGuardSupported input).operations (size I)).interactionValuesWith _ env =
    [octetsChannel.pulledIfValue (valueFromOffset I 0 env).2 (valueFromOffset I 0 env).1.octets]
  rw [Guarded.main_interactionValuesWith]
  change (((groupMain input.1).operations (size I)).interactionValuesWith _ env).map _ = _
  have raw : ((groupMain input.1).operations (size I)).interactionsWith octetsChannel.toRaw =
      [(octetsChannel.pulled input.1.octets).toRaw] := by
    rw [Operations.interactionsWith,group_ledger]
    simp [octetsChannel,sliceChannel,positionChannel,blockChannel,circuit_norm]
  have proj (i : Var I SP1Field) : eval env i.1.octets = (eval env i).1.octets := by simp only [I,circuit_norm]
  rw [Operations.interactionValuesWith,raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulled,Channel.pulledValue,Channel.pulledIfValue,mul_one,
    Guarded.eval_activity,proj,input,eval_varFromOffset_valueFromOffset]

/-- Raw constraints alone authenticate the actual bit output whenever the decoder is enabled. -/
theorem decoder_valid_at (env : Environment SP1Field) (checked : (wordComponent (p := SP1Prime)).operations.ConstraintsHold env) :
    let r := valueFromOffset (ProvablePair WordRow field) 0 env
    IsBool r.2 ∧ (r.2 = 1 → r.1.Valid ∧ physicalOctets env = r.1.octets) := by
  let c := wordComponent (p := SP1Prime)
  have guarantees : c.operations.FullGuarantees env := by
    rw [Component.guarantees_iff,Component.rowOperations,Operations.guarantees_iff _ _ _ (c.circuit.in_channels_or_guarantees_full _ _ env)]
    intro ch mem
    have known : ch = WriteBuffer.wordChannel.toRaw := by
      change ch ∈ [WriteBuffer.wordChannel.toRaw] at mem
      exact List.mem_singleton.mp mem
    subst ch
    exact Operations.channelGuarantees_of_trivial _ (by simp [WriteBuffer.wordChannel,Channel.toRaw]) _ _
  have result := (c.weakSoundness (fun _ => trivial) checked guarantees).1
  let r := valueFromOffset (ProvablePair WordRow field) 0 env
  change IsBool r.2 ∧ (r.2 = 1 → r.1.read.value.isU64 ∧ c.rowOutput env = WordOctets.decode r.1.read.value) at result
  refine ⟨result.1,fun on => ⟨WordRow.valid_of_bounded _ ((result.2 on).1),?_⟩⟩
  exact congrArg (fun bs => (⟨r.1.read.key,r.1.read.clock,bs⟩ : Octets SP1Field)) (result.2 on).2

/-- At zero activity, every assignment to the keyed read and all 64 local bit cells satisfies
the physical decoder constraints. -/
theorem decoder_constraints_of_inactive (env : Environment SP1Field)
    (inactive : (valueFromOffset (ProvablePair WordRow field) 0 env).2 = 0) :
    (wordComponent (p := SP1Prime)).operations.ConstraintsHold env := by
  let I := ProvablePair WordRow field
  let input := varFromOffset I (F := SP1Field) 0
  have off : env input.2 = 0 := by
    rw [Guarded.eval_activity]
    simpa only [input,eval_varFromOffset_valueFromOffset] using inactive
  apply (Component.constraintsHold_iff _).mpr
  apply Circuit.constraintsHold_toFlat_iff.mp
  change ConstraintsHoldFlat env ((Guarded.main wordCircuit wordGuardSupported input).operations (size I)).toFlat
  rw [Guarded.main_toFlat]
  have lookupFree : FlatOperation.lookups ((wordCircuit.main input.1).operations (size I)).toFlat = [] := by
    rw [← GeneralFormalCircuit.toSubcircuit_toFlat]
    exact wordGuardSupported.noLookups _ _
  exact ⟨by simp [Expression.eval,off],FlatOperation.constraints_guard_zero input.2 _ lookupFree env off⟩

end SP1Clean.WriteEffects
