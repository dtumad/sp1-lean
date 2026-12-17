module

public import SP1Clean.Proofs.Chips.SyscallInstrsChip.Formal
public import SP1Clean.Native.Operations.PrecompileCodeGuard
public import SP1Clean.FormalModel.Contracts.HostCall
public import SP1Clean.Native.Witgen.StateDemand

/-! # Supervisor instruction row for the eight inline calls and Keccak -/

public section

open Clean

namespace SP1Clean.Native.Keccak.Syscall

open Circuit
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Compose the instruction-row circuit with the supervisor profile's full-register code check. -/
@[expose] def main (input : Var SyscallInstrsChip.Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let _ ← SyscallInstrsChip.circuit input
  assertion PrecompileCodeGuard.circuit ⟨input.op_a_memory.prev_value, input.is_real⟩

instance elaborated : ElaboratedCircuit (ZMod p) SyscallInstrsChip.Inputs unit main := by
  elaborate_circuit_with { channelsWithGuarantees := SyscallInstrsChip.elaborated.channelsWithGuarantees }

/-- Verified instruction row admitting the eight inline calls and Keccak. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) SyscallInstrsChip.Inputs unit where
  main
  elaborated
  Spec input _ _ := SyscallInstrsChip.Spec input ∧
    PrecompileCodeGuard.Spec ⟨input.op_a_memory.prev_value, input.is_real⟩
  ProverAssumptions input _ _ := SyscallInstrsChip.RowContract input ∧
    PrecompileCodeGuard.Spec ⟨input.op_a_memory.prev_value, input.is_real⟩
  channelsWithRequirements := [Channels.memoryChannel.toRaw]
  soundness := by
    circuit_proof_start [SyscallInstrsChip.circuit, PrecompileCodeGuard.circuit]
    exact h_holds
  completeness := by
    circuit_proof_start [SyscallInstrsChip.circuit, PrecompileCodeGuard.circuit]
    exact h_assumptions

/-- Multiplicity on the existing inline-handler receipt after selecting the full x5 profile. -/
@[expose] def inlineGate {α : Type} [Mul α] [Sub α] (r : SyscallInstrsChip.Inputs α) : α :=
  r.is_real - r.is_real * r.op_a_memory.prev_value[1]

/-- Supply the eight inline handlers while the released syscall bus routes the precompile. -/
@[expose] def hostMain (input : Var SyscallInstrsChip.Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let _ ← circuit input
  HostCallChip.channel.pushIf (inlineGate input) (HostCallChip.message input)

instance hostElaborated : ElaboratedCircuit (ZMod p) SyscallInstrsChip.Inputs unit hostMain := by
  elaborate_circuit_with { channelsWithGuarantees := SyscallInstrsChip.elaborated.channelsWithGuarantees }

/-- The supervisor ECALL component retains the native inline-host handoff name and CPU demand mode. -/
@[expose] def hostCircuit : GeneralFormalCircuit (ZMod p) SyscallInstrsChip.Inputs unit where
  name := "sp1.native.host_call"
  main := hostMain
  elaborated := hostElaborated
  Spec := circuit.Spec
  ProverAssumptions := circuit.ProverAssumptions
  channelsWithRequirements := [Channels.memoryChannel.toRaw, HostCallChip.channel.toRaw]
  soundness := by
    circuit_proof_start [hostMain, circuit, HostCallChip.channel]
    exact h_holds
  completeness := by
    circuit_proof_start [hostMain, circuit, HostCallChip.channel]
    exact h_assumptions

/-- State-driven physical ECALL rows for a supervisor machine with Keccak enabled. -/
@[expose] def component : Air.Flat.Component (ZMod p) where
  circuit := hostCircuit
  generation := SP1Clean.Native.Witgen.stateDemand (hostCircuit (p := p)).name (·.state) (·.is_real)

end SP1Clean.Native.Keccak.Syscall
