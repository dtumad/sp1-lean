module

public import SP1Clean.FormalModel.Contracts.WriteEffects
public import SP1Clean.FormalModel.Contracts.WriteBuffer
public import SP1Clean.Native.Operations.WriteDescriptor
public import SP1Clean.Native.Operations.WriteWordOctets

/-! # Header and word receipts for released WRITE effects

Each header emits one classified effect request, including zero-length writes. Each received word
emits all eight bounded bytes in address order, independent of descriptor and length.
-/

public section

open Clean

namespace SP1Clean.WriteEffects
open Circuit Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Classification is deterministic on the complete descriptor of the incoming packet. -/
@[expose] def Request.Valid (r : Request (ZMod p)) : Prop :=
  r.header.descriptor.isU64 ∧ r.route = ((WriteRoute.ofDescriptor r.header.descriptor.toBitVec64).tag : ZMod p)

/-- The row compiler reads the original packet, including the exact observed x12 length. -/
@[expose] def Request.populate (h : WritePacket.Header (ZMod p)) : Request (ZMod p) :=
  ⟨h, (WriteRoute.ofDescriptor h.descriptor.toBitVec64).tag⟩

omit [Fact (2 ^ 17 < p)] in
theorem Request.populate_valid (h : WritePacket.Header (ZMod p)) (bound : h.descriptor.isU64) :
    (Request.populate h).Valid := ⟨bound, rfl⟩

/-- Classify the descriptor in the original header and publish the resulting route. -/
@[expose] def requestMain (r : Var Request (ZMod p)) : Circuit (ZMod p) Unit := do
  let route ← WriteDescriptor.circuit r.header.descriptor
  assertZero (r.route - route)
  WriteBuffer.effectHeaderChannel.pull r.header
  requestChannel.push r

instance requestElaborated : ElaboratedCircuit (ZMod p) Request unit requestMain := by elaborate_circuit

/-- One checked route and its original clock, address, length and descriptor. -/
@[expose] def requestCircuit : GeneralFormalCircuit (ZMod p) Request unit where
  name := "sp1.native.write_route"
  main := requestMain
  elaborated := requestElaborated
  Spec r _ _ := r.Valid
  ProverAssumptions r _ _ := r.Valid
  channelsWithRequirements := [requestChannel.toRaw]
  soundness := by
    circuit_proof_start [requestMain, WriteDescriptor.circuit, WriteBuffer.effectHeaderChannel, requestChannel]
    obtain ⟨⟨bounded, tag⟩, same⟩ := h_holds
    exact ⟨bounded, (sub_eq_zero.mp same).trans tag⟩
  completeness := by
    circuit_proof_start [requestMain, WriteDescriptor.circuit, WriteBuffer.effectHeaderChannel, requestChannel]
    exact ⟨h_assumptions.1, sub_eq_zero.mpr (h_assumptions.2.trans (h_env h_assumptions.1).2.symm)⟩

/-- The decoded payload preserves the key and incoming clock from the word read. -/
@[expose] def WordRow.octets (r : WordRow (ZMod p)) : Octets (ZMod p) :=
  ⟨r.read.key,r.read.clock,WordOctets.decode r.read.value⟩

/-- Copy the complete observed read into the decoder. All bit witnesses are generated locally. -/
@[expose] def WordRow.populate (read : WriteProbe.Read (ZMod p)) : WordRow (ZMod p) := ⟨read⟩

/-- Every lane is the correct bounded extraction from the authenticated word. -/
@[expose] def WordRow.Valid (r : WordRow (ZMod p)) : Prop :=
  ∀ i : Fin 8, r.octets.bytes[i].val < 256 ∧
    BitVec.ofNat 8 r.octets.bytes[i].val = r.read.value.toBitVec64.extractLsb' (8 * i.val) 8

theorem WordRow.valid_of_bounded (r : WordRow (ZMod p)) (bound : r.read.value.isU64) : r.Valid :=
  WordOctets.valid r.read bound

/-- Decode the authenticated limbs and publish the resulting octets at the sampled read's clock. -/
@[expose] def wordMain (r : Var WordRow (ZMod p)) : Circuit (ZMod p) (Var (fields 8) (ZMod p)) := do
  WriteBuffer.wordChannel.pull r.read
  let bytes ← WordOctets.circuit r.read.value
  octetsChannel.push ⟨r.read.key,r.read.clock,bytes⟩
  return bytes

instance wordElaborated : ElaboratedCircuit (ZMod p) WordRow (fields 8) wordMain := by elaborate_circuit

/-- The returned octets are the same expressions sent by the enabled native decoder. -/
@[expose] def wordCircuit : GeneralFormalCircuit (ZMod p) WordRow (fields 8) where
  name := "sp1.native.write_octets"
  main := wordMain
  elaborated := wordElaborated
  Spec r bytes _ := r.read.value.isU64 ∧ bytes = WordOctets.decode r.read.value
  ProverAssumptions r _ _ := r.read.value.isU64
  channelsWithRequirements := [octetsChannel.toRaw]
  soundness := by
    circuit_proof_start [wordMain,WordOctets.circuit,WriteBuffer.wordChannel,octetsChannel]
    exact h_holds
  completeness := by
    circuit_proof_start [wordMain,WordOctets.circuit,WriteBuffer.wordChannel,octetsChannel]
    exact h_assumptions

theorem WordRow.populate_honest (read : WriteProbe.Read (ZMod p)) (bound : read.value.isU64)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    wordCircuit.ProverAssumptions (WordRow.populate read) data hint := bound

end SP1Clean.WriteEffects
