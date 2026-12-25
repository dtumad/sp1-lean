module

public import SP1Clean.Native.Operations.WriteEffects
public import SP1Clean.Proofs.Operations.WriteBufferPhysical
import ToClean.Circuit.InteractionRecovery

/-! # Physical native WRITE effect request and complete word decoding

Both demand modes check the entire selected incoming receipt. A header is unique at its incoming
clock and a word uses its clock and absolute aligned byte address. Padding retains zero-weight
occurrences on the same private channels as the corresponding active rows.
-/

public section

open Clean

namespace SP1Clean.WriteEffects
open Circuit Air.Flat Channels
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

private theorem request_lookups (input : Var Request (ZMod p)) (offset : ℕ) :
    ((requestMain input).operations offset).lookups = [] := by
  simp [requestMain, WriteDescriptor.circuit, WriteDescriptor.main, WordRangeCheck.circuit,
    WordRangeCheck.main, Gadgets.ToBits.rangeCheck, Gadgets.ToBits.toBits, Gadgets.ToBits.main,
    Gadgets.IsZeroField.circuit, Gadgets.Equality.circuit, Gadgets.Equality.main, circuit_norm, Operations.lookups]

private theorem word_lookups (input : Var WordRow (ZMod p)) (offset : ℕ) :
    ((wordMain input).operations offset).lookups = [] := by
  simp [wordMain,WordOctets.circuit,circuit_norm,Operations.lookups]

/-- Full unguarded ledger of the request row. The deterministic classifier adds no interactions. -/
theorem request_interactions (r : Var Request (ZMod p)) (offset : Nat) (ch : RawChannel (ZMod p)) :
    ((requestMain r).operations offset).interactionsWith ch =
      [(WriteBuffer.effectHeaderChannel.pulled r.header).toRaw, (requestChannel.pushed r).toRaw].filter
        (fun i => decide (i.channel = ch)) := by
  have empty : (FlatOperation.interactions (WriteDescriptor.circuit.toSubcircuit offset r.header.descriptor).ops.toFlat).filter
      (fun i => decide (i.channel = ch)) = [] := by
    rw [GeneralFormalCircuit.toSubcircuit_interactions]
    exact InteractionRecovery.interactionsWith_main_eq_nil WriteDescriptor.circuit.base ch _ _
      (by simp [WriteDescriptor.circuit, WriteDescriptor.elaborated, circuit_norm])
  simp only [requestMain, circuit_norm, empty, List.nil_append, List.filter_cons, List.filter_nil]

/-- Every symbolic occurrence of the word decoder, including its actual local output bits. -/
theorem word_ledger (r : Var WordRow (ZMod p)) (offset : Nat) :
    ((wordMain r).operations offset).interactions =
      [(WriteBuffer.wordChannel.pulled r.read).toRaw,(octetsChannel.pushed
        ⟨r.read.key,r.read.clock,WordOctets.circuit.output r.read.value offset⟩).toRaw] := by
  simp only [wordMain,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,WordOctets.circuit,
    WordOctets.interactions]

instance requestGuardSupported : Guarded.Supported (requestCircuit (p := p)) :=
  Guarded.Supported.of_emitted_requirements _ request_lookups
    (by
      intro ch mem
      have known : ch = WriteBuffer.effectHeaderChannel.toRaw ∨ ch = requestChannel.toRaw := by
        simpa [GeneralFormalCircuit.channels, requestCircuit, requestElaborated, WriteDescriptor.circuit,
          WriteDescriptor.elaborated, circuit_norm, or_comm] using mem
      rcases known with rfl | rfl <;> infer_instance)
    (by
      intro input offset selected required _ interaction member
      obtain rfl := List.mem_singleton.mp required
      change interaction ∈ ((requestMain input).operations offset).interactionsWith requestChannel.toRaw at member
      rw [request_interactions] at member
      simp [WriteBuffer.effectHeaderChannel, requestChannel, circuit_norm] at member
      subst interaction
      rfl)

instance wordGuardSupported : Guarded.Supported (wordCircuit (p := p)) :=
  Guarded.Supported.of_emitted_requirements _ word_lookups
    (by
      intro ch mem
      have known : ch = WriteBuffer.wordChannel.toRaw ∨ ch = octetsChannel.toRaw := by
        simpa [GeneralFormalCircuit.channels, wordCircuit, wordElaborated, WordOctets.circuit,circuit_norm, or_comm] using mem
      rcases known with rfl | rfl <;> infer_instance)
    (by
      intro input offset selected required _ interaction member
      obtain rfl := List.mem_singleton.mp required
      change interaction ∈ ((wordMain input).operations offset).interactionsWith octetsChannel.toRaw at member
      rw [Operations.interactionsWith,word_ledger] at member
      simp [WriteBuffer.wordChannel, octetsChannel, circuit_norm] at member
      subst interaction
      rfl)

/-- One guarded classification per header even when the buffer is empty or ignored. -/
@[expose] def requestComponent : Component (ZMod p) where
  circuit := Guarded.circuit requestCircuit inferInstance
  generation := Witgen.HintIndex.unitDemandKeys (requestCircuit (p := p)).name WriteBuffer.effectHeaderChannel .push
    (fun h => [WriteBuffer.hintKey h.clock]) (fun row => row.1.header) (fun row => row.2)
  Assumptions := (Guarded.circuit requestCircuit inferInstance).Assumptions
  circuit_assumptions_of_assumptions := fun _ _ _ _ _ assumed => assumed

/-- Decode every observed word independent of descriptor, preserving all partial-word lanes. -/
@[expose] def wordComponent : Component (ZMod p) where
  circuit := Guarded.circuit wordCircuit inferInstance
  generation := Witgen.HintIndex.unitDemandKeys (wordCircuit (p := p)).name WriteBuffer.wordChannel .push
    (fun r => [WriteBuffer.hintKey r.clock, WriteBuffer.hintKey r.key]) (fun row => row.1.read) (fun row => row.2)
  Assumptions := (Guarded.circuit wordCircuit inferInstance).Assumptions
  circuit_assumptions_of_assumptions := fun _ _ _ _ _ assumed => assumed

/-- Ten read cells, one activity cell and 64 local bit witnesses constitute each physical row. -/
theorem wordComponent_width : (wordComponent (p := p)).width = 75 := by
  rw [Component.width,GeneralFormalCircuit.size_eq]
  rfl

/-- The original activity gate masks the 68 decoder assertions and adds its own boolean check. -/
theorem wordComponent_constraints : (wordComponent (p := p)).operations.constraints.length = 69 := by
  rw [Component.constraints_eq]
  change ((Guarded.main wordCircuit wordGuardSupported (varFromOffset (ProvablePair WordRow field) 0)).operations
    (size (ProvablePair WordRow field))).constraints.length = 69
  rw [Guarded.main_constraints,List.length_cons,List.length_map]
  simp only [wordCircuit,wordMain,circuit_norm,WordOctets.circuit,WordOctets.constraint_count]

end SP1Clean.WriteEffects
