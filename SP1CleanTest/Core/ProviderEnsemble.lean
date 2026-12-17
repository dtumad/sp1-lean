module

import SP1Clean.Proofs.Chips.ProgramProviderChip
public import SP1Clean.Proofs.Chips.MemoryProviderChip
public import SP1Clean.Proofs.Chips.MemoryFinalizeChip
public import Clean.Air.OrderedChannel

/-! # Provider composition through Clean's ordered channels

The Program and Memory providers can finish their structural channels, and the Memory finalizer
can consume the finished Memory channel. These small constructions exercise the upstream
`SoundEnsemble` interface, including distinct canonical table names. Whole-machine grounding is
proved by the library's complete ensemble; these examples supply no additional execution premise.
-/

public section

namespace SP1CleanTest.ProviderEnsemble
open Circuit Air.Flat SP1Clean SP1Clean.Channels

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

private def program (PublicIO : TypeMap) [ProvableType PublicIO] :
    SoundEnsemble (ZMod p) PublicIO Balance.logUp :=
  SoundEnsemble.empty (ZMod p) PublicIO Balance.logUp
    |>.addChannel programChannel.toRaw
    |>.addTable ProgramProviderChip.component
        (by simp [circuit_norm, ProgramProviderChip.component, ProgramProviderChip.circuit])
        (by simp [circuit_norm, ProgramProviderChip.component, ProgramProviderChip.circuit]) (by simp [circuit_norm])
    |>.markFinished programChannel.toRaw

private def memory (PublicIO : TypeMap) [ProvableType PublicIO] :
    SoundEnsemble (ZMod p) PublicIO Balance.logUp :=
  SoundEnsemble.empty (ZMod p) PublicIO Balance.logUp
    |>.addChannel memoryChannel.toRaw
    |>.addTable MemoryProviderChip.component
        (by simp [circuit_norm, MemoryProviderChip.component, MemoryProviderChip.circuit])
        (by simp [circuit_norm, MemoryProviderChip.component, MemoryProviderChip.circuit]) (by simp [circuit_norm])
    |>.markFinished memoryChannel.toRaw

private def boundary (PublicIO : TypeMap) [ProvableType PublicIO] :
    SoundEnsemble (ZMod p) PublicIO Balance.logUp :=
  memory (p := p) PublicIO
    |>.addTable MemoryFinalizeChip.component
        (by simp [circuit_norm, MemoryFinalizeChip.component, MemoryFinalizeChip.circuit, memory])
        (by simp [circuit_norm, MemoryFinalizeChip.component, MemoryFinalizeChip.circuit, memory])
        (by simp [circuit_norm, MemoryFinalizeChip.component, MemoryFinalizeChip.circuit,
          MemoryProviderChip.component, MemoryProviderChip.circuit, memory])

theorem programFinished (PublicIO : TypeMap) [ProvableType PublicIO] :
    (programChannel (p := p)).toRaw ∈ (program (p := p) PublicIO).finished := by
  simp [program, circuit_norm]

theorem memoryFinished (PublicIO : TypeMap) [ProvableType PublicIO] :
    (memoryChannel (p := p)).toRaw ∈ (boundary (p := p) PublicIO).finished := by
  simp [boundary, memory, circuit_norm]

theorem boundaryComponents (PublicIO : TypeMap) [ProvableType PublicIO] :
    (boundary (p := p) PublicIO).tables =
      [MemoryFinalizeChip.component, MemoryProviderChip.component] := rfl

theorem boundaryNames (PublicIO : TypeMap) [ProvableType PublicIO] :
    ((boundary (p := p) PublicIO).tables.map (·.circuit.name)) =
      ["sp1.native.memory_finalize", "sp1.native.memory_init"] := rfl

end SP1CleanTest.ProviderEnsemble
