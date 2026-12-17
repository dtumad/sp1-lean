module

public import SP1Clean.FormalModel.Contracts.HostRamBytes
public import SP1Clean.Circuits.Gadgets.U16toU8Safe
public import SP1Clean.Semantics.Specs.U16toU8Bytes

/-! # A byte-decoding consumer of host RAM reads

Compose the existing safe limb-to-byte decoder and consume exactly the supplied read message.
Its low-byte columns are computed by the constructor; the high bytes are circuit expressions.
There are no extra physical Memory accesses or witness-program cells.
-/

public section

open Clean

namespace SP1Clean.HostRamBytes

open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

@[expose] def bytes {R : Type} [Sub R] [Mul R] (inverse : R) (input : Inputs R) : Vector R 8 :=
  U16toU8OperationSafe.bytes inverse input.read.value input.low

@[expose] def populate (read : HostRamReadChip.Message (ZMod p)) : Inputs (ZMod p) :=
  ⟨read, (U16toU8OperationSafe.populate read.value).low_bytes⟩

@[expose] def ProverAssumptions (input : Inputs (ZMod p)) : Prop :=
  input.read.Valid ∧ input.low = (U16toU8OperationSafe.populate input.read.value).low_bytes

@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var (fields 8) (ZMod p)) := do
  assertion U16toU8OperationSafe.circuit ⟨input.read.value, ⟨input.low⟩, 1⟩
  HostRamReadChip.channel.pull input.read
  return bytes (Expression.const (256 : ZMod p)⁻¹) input

instance elaborated : ElaboratedCircuit (ZMod p) Inputs (fields 8) main := by
  elaborate_circuit

end SP1Clean.HostRamBytes
