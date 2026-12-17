module

public import SP1Clean.Native.Chips.Keccak.Address
public import SP1Clean.Native.Chips.Keccak.Permute
public import SP1Clean.Proofs.Operations.AddrAddOperation.Address
public import SP1Clean.Native.Readers.MemoryAccess

/-! # KeccakPermuteControl in the supervisor profile

The controller receives the syscall, sends the 25 initial words at round zero, receives
the 25 final words at round 24, and performs paired accesses at times t and t+1.
-/

public section

open Clean

namespace SP1Clean.Native.Keccak.Controller
open Circuit Circuits.Types

/-- Physical columns of a released supervisor Keccak controller row. -/
structure Inputs (F : Type) where
  /-- High 24 bits of the syscall clock. -/
  clkHigh : F
  /-- Low 24 bits of the syscall clock. -/
  clkLow : F
  /-- Base address of the 200-byte state and its bound witnesses. -/
  stateAddr : AddressGuard.Cols F
  /-- Effective address witnesses for the 25 consecutive lanes. -/
  addrs : ProvableVector Circuits.Types.AddrAddOperation 25 F
  /-- Multiplicity of this syscall and its associated interactions. -/
  real : F
  /-- Memory records for the lanes at the syscall clock. -/
  reads : ProvableVector MemoryAccessCols 25 F
  /-- Memory records for the lanes one tick after the reads. -/
  writes : ProvableVector MemoryAccessCols 25 F
  /-- Four little-endian output limbs per lane. -/
  finalValue : ProvableVector Word 25 F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 17 < p)]
local instance : Fact (2 ^ 16 < p) := ⟨by have := large.out; omega⟩

/-- Apply the lane offset to the syscall's base pointer. -/
@[expose] def addressInput {α : Type} [Zero α] (row : Inputs α) (i : Fin 25) (offset : α) :
    SP1Clean.AddrAddOperation.Inputs α :=
  ⟨Address.asWord row.stateAddr.addr, #v[offset, 0, 0, 0], row.addrs[i], row.real⟩

/-- Read a lane at the syscall clock while preserving its value. -/
@[expose] def readInput {α : Type} [Sub α] [One α] (row : Inputs α) (i : Fin 25) : Readers.MemoryAccess.Inputs α :=
  let addr := row.addrs[i].value
  ⟨row.reads[i], row.clkHigh, row.clkLow - 1, addr[0], addr[1], addr[2], row.reads[i].prev_value, row.real⟩

/-- Write the corresponding permutation output one tick after the read. -/
@[expose] def writeInput {α : Type} (row : Inputs α) (i : Fin 25) : Readers.MemoryAccess.Inputs α :=
  let addr := row.addrs[i].value
  ⟨row.writes[i], row.clkHigh, row.clkLow, addr[0], addr[1], addr[2], row.finalValue[i], row.real⟩

/-- Round-zero message carrying the words observed in guest memory. -/
@[expose] def startMsg {α : Type} [Zero α] (row : Inputs α) : Permute.Message α :=
  ⟨row.clkHigh, row.clkLow, row.stateAddr.addr, 0, (row.reads.map (·.prev_value)).flatten⟩

/-- Round-24 message carrying the words written to guest memory. -/
@[expose] def stopMsg {α : Type} [OfNat α 24] (row : Inputs α) : Permute.Message α :=
  ⟨row.clkHigh, row.clkLow, row.stateAddr.addr, 24, row.finalValue.flatten⟩

/-- Connect the syscall, both permutation endpoints and the 50 memory accesses. -/
@[expose] def main (row : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  assertZero (row.real * (row.real - 1))
  assertion AddressGuard.circuit ⟨row.stateAddr, row.real⟩
  Channels.syscallChannel.pullIf row.real ⟨row.clkHigh, row.clkLow, 9, row.stateAddr.addr, #v[0, 0, 0]⟩
  Permute.channel.pushIf row.real (startMsg row)
  Permute.channel.pullIf row.real (stopMsg row)
  Circuit.forEach (Vector.finRange 25) fun i =>
    assertion SP1Clean.AddrAddOperation.circuit (addressInput row i (.const ((8 * i.val : ℕ) : ZMod p)))
  Circuit.forEach (Vector.finRange 25) fun i => do
    let _ ← Readers.MemoryAccess.circuit (readInput row i)
    let _ ← Readers.MemoryAccess.circuit (writeInput row i)

/-- Address, value and clock conditions used by the lane access circuits. -/
@[expose] def Assumptions (row : Inputs (ZMod p)) : Prop :=
  ∀ i, SP1Clean.AddrAddOperation.Assumptions (addressInput row i ((8 * i.val : ℕ) : ZMod p)) ∧
    Readers.MemoryAccess.Assumptions (readInput row i) ∧ Readers.MemoryAccess.Assumptions (writeInput row i)

/-- Supervisor buffer checks and the address and memory contracts for every lane. -/
@[expose] def Spec (row : Inputs (ZMod p)) : Prop :=
  AddressGuard.Spec ⟨row.stateAddr, row.real⟩ ∧
    ∀ i, SP1Clean.AddrAddOperation.Spec (addressInput row i ((8 * i.val : ℕ) : ZMod p)) ∧
      Readers.MemoryAccess.Spec (readInput row i) ∧ Readers.MemoryAccess.Spec (writeInput row i)

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by
  elaborate_circuit_with { channelsWithGuarantees := [Channels.byteChannel.toRaw,
    Channels.memoryChannel.toRaw, Channels.syscallChannel.toRaw, Permute.channel.toRaw] } using by
      refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
      simp [circuit_norm, List.subset_def]

/-- Verified supervisor controller with its syscall, memory and permutation interactions. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Inputs unit where
  name := "KeccakPermuteControl"
  main
  elaborated
  Assumptions row _ := Assumptions row
  ProverAssumptions row _ _ := Assumptions row ∧ Spec row
  Spec row _ _ := Spec row
  channelsWithRequirements := [Channels.memoryChannel.toRaw, Permute.channel.toRaw, Channels.syscallChannel.toRaw]
  requirementsChannelsLawful := by
    simp [main, circuit_norm, List.subset_def, AddressGuard.circuit, SP1Clean.AddrAddOperation.circuit,
      Readers.MemoryAccess.circuit]
  computableWitnesses := FormalCircuitBase.computableWitnesses_unit_of_localLength_zero elaborated
    (fun _ => by rfl)
  soundness := by
    circuit_proof_start [AddressGuard.circuit, SP1Clean.AddrAddOperation.circuit,
      Readers.MemoryAccess.circuit, Channels.syscallChannel, Permute.channel]
    simp only [readInput, writeInput, addressInput, circuit_norm, Address.asWord,
      Readers.MemoryAccess.AssumptionsD, Readers.MemoryAccess.SpecD] at *
    obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := h_input
    obtain ⟨gate, address, add, memory⟩ := h_holds
    have binary := IsBool.iff_mul_sub_one.mpr gate
    exact ⟨⟨address, fun i => ⟨add i (h_assumptions i).1, (memory i).1 (h_assumptions i).2.1,
      (memory i).2 (h_assumptions i).2.2⟩⟩, binary, binary, fun i => (h_assumptions i).2⟩
  completeness := by
    circuit_proof_start [AddressGuard.circuit, SP1Clean.AddrAddOperation.circuit,
      Readers.MemoryAccess.circuit, Channels.syscallChannel, Permute.channel]
    simp only [readInput, writeInput, addressInput, circuit_norm, Address.asWord,
      Readers.MemoryAccess.ProverAssumptionsD] at *
    obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := h_input
    obtain ⟨assumptions, address, rows⟩ := h_assumptions
    exact ⟨IsBool.iff_mul_sub_one.mp address.1, address,
      fun i => ⟨(assumptions i).1, (rows i).1⟩,
      fun i => ⟨⟨(assumptions i).2.1, (rows i).2.1⟩, (assumptions i).2.2, (rows i).2.2⟩⟩

/-- Every effective RAM address of a live controller is the unwrapped base plus 8i. -/
theorem effectiveAddress {row : Inputs (ZMod p)} (valid : Spec row) (active : row.real = 1)
    (bounded : Address.Bounded row.stateAddr.addr) (i : Fin 25) :
    Address.Bounded row.addrs[i].value ∧
      Address.toNat row.addrs[i].value = Address.toNat row.stateAddr.addr + 8 * i.val := by
  have offset : Word.toNat (#v[((8 * i.val : ℕ) : ZMod p), 0, 0, 0]) = 8 * i.val := by
    calc
      _ = (((8 * i.val : ℕ) : ZMod p)).val := by simp [Word.toNat_def]
      _ = _ := ZMod.val_natCast_of_lt (by have := large.out; omega)
  have check := (valid.2 i).1
  change SP1Clean.AddrAddOperation.Spec ⟨Address.asWord row.stateAddr.addr,
    #v[((8 * i.val : ℕ) : ZMod p), 0, 0, 0], ⟨row.addrs[i].value⟩, row.real⟩ at check
  rw [active] at check
  have sum := SP1Clean.AddrAddOperation.exact_sum _ _ (row.addrs[i].value) check (by
    rw [Address.toNat_asWord, offset]
    have := Address.toNat_lt bounded
    omega)
  exact ⟨sum.1, by simpa only [Address.toNat_asWord, offset] using sum.2.1⟩

end SP1Clean.Native.Keccak.Controller
