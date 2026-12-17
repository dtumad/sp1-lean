module

public import Clean.Air.FlatComponent
public import ToClean.Air.HintIndex
public import SP1Clean.Circuits.Channels.Channels
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
import Clean.Utils.Tactics
import Clean.Utils.Tactics.ProvableStructDeriving
public import Clean.Gadgets.Boolean

/-! # The in-circuit Memory-boundary finalizer (pull side of SP1's memory init/finalize chips)

The pull twin of `MemoryProviderChip` (`Proofs/Chips/MemoryProviderChip.lean`). On the W11-flipped
Memory bus every per-address access chain leaves **two** unmatched endpoints: the first access's
read-prior (a chip `pullIf`, cancelled by the init provider's boundary *push*) and the last access's
write/read-back (a chip `pushIf`, which nothing pulls). Without an in-circuit **finalize pull** the
memory channel's `BalancedInteractions` is unsatisfiable for any real execution — the bus could never
close. This chip is that finalize row: it reads an explicit **boolean** multiplicity `m` (inline shallow
`assertZero (m*(m-1))`, the Phase-0c gate idiom, so the capstone seam can extract mult-binarity from
`ConstraintsHold.Shallow` — the field→ℤ balance translation needs every memory-bus multiplicity in
`{-1, 0, 1}`; SP1's memory-global finalize chip is likewise one boolean-gated row per address) and
`pullIf m`-pulls the claimed final record.

A pull *receives* the channel guarantee (`MemoryMsg.isU64`) and owes nothing, so
`channelsWithRequirements = []` and the local `Spec` is `True` — the finalize row's meaning (its key
really is the last access of its address chain) is a bus-balance fact established at the capstone
(`Soundness/ProviderBindings.lean`), not a per-row constraint. -/

public section

open Clean

namespace SP1Clean.MemoryFinalizeChip

open Circuit
open SP1Clean.Channels (memoryChannel MemoryMsg)

variable {p : ℕ} [Fact p.Prime]

/-- One memory-finalize row: the claimed final message and its boolean activity selector. -/
structure Inputs (F : Type) where
  clk_high : F
  clk_low : F
  addr0 : F
  addr1 : F
  addr2 : F
  value : Word F
  multiplicity : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Forget the provider-only multiplicity column and recover the Memory-bus payload. -/
@[expose] def Inputs.toMessage {R : Type} (input : Inputs R) : MemoryMsg R where
  clk_high := input.clk_high
  clk_low := input.clk_low
  addr0 := input.addr0
  addr1 := input.addr1
  addr2 := input.addr2
  value := input.value

omit [Fact p.Prime] in
/-- The selector is the field immediately following the nine-field Memory message prefix. -/
@[circuit_norm] theorem Inputs.varFromOffset_multiplicity (offset : ℕ) :
    (varFromOffset Inputs offset : Var Inputs (ZMod p)).multiplicity =
      var { index := offset + size MemoryMsg } := by
  simp only [circuit_norm]

/-- Read a boolean multiplicity `m` and pull the claimed final memory record `input.message` with
multiplicity `m` (the flipped bus's finalize side: the pull cancelling the chain's last push). -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  assertZero (input.multiplicity * (input.multiplicity - 1))
  memoryChannel.pullIf input.multiplicity input.toMessage

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by
  elaborate_circuit_with {
    channelsWithGuarantees := [memoryChannel.toRaw]
  }

@[circuit_norm] lemma channelsWithGuarantees_eq :
    ((elaborated (p := p)).channelsWithGuarantees : List (RawChannel (ZMod p))) =
      [memoryChannel.toRaw] := rfl
@[circuit_norm] lemma localLength_eq (x : Var Inputs (ZMod p)) :
    (elaborated (p := p)).localLength x = 0 := rfl

/-- The Memory-boundary finalizer: pulls the claimed final record of an address chain. `Spec := True`
(a pull receives the `isU64` guarantee and owes nothing on the verifier side; the finalize key's
validity is a bus-balance fact at the capstone, not a per-row constraint). `ProverAssumptions` is
the channel guarantee `MemoryMsg.isU64 ∧ MemoryMsg.ClkBound`: a pull's *completeness* must exhibit the
pulled record's guarantee — in a real trace the finalize value is the chain's last written word, already
`U64`, at that chain's last access clock, already `< 2^24`; it also supplies the explicit boolean
selector. The off-gate obligations (a pull at
a multiplicity other than `-1`/`0` would act as a send) are vacuous under the boolean gate
(`off_gate_vacuous`). -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Inputs unit where
  name := "sp1.native.memory_finalize"
  main
  Spec _ _ _ := True
  ProverAssumptions input _ _ := MemoryMsg.isU64 input.toMessage ∧
    MemoryMsg.ClkBound input.toMessage ∧ (input.multiplicity = 0 ∨ input.multiplicity = 1)
  channelsWithRequirements := []
  soundness := by
    circuit_proof_start [Inputs.toMessage]
    have hb : input_multiplicity * (input_multiplicity - 1) = 0 := h_holds.1
    exact bool_of_mul_pred hb
  completeness := by
    circuit_proof_start [Inputs.toMessage]
    refine ⟨?_, fun _ => ⟨h_assumptions.1, h_assumptions.2.1⟩⟩
    rcases h_assumptions.2.2 with h | h <;> simp [h]
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, main, ← IsBool.iff_mul_sub_one, IsBool]
    tauto

/-- Final records are selected by their full 48-bit address, with the complete record
checked before routing. The authenticated assembly additionally enforces its final inventory. -/
@[expose] def generation : Air.Flat.WitnessGeneration.Generation (ZMod p) Inputs :=
  let read (message : Var MemoryMsg (ZMod p)) : Inputs (Clean.FExpr (ZMod p)) :=
    Witgen.HintIndex.input (circuit (p := p)).name
      (message.addr0.val + message.addr1.val * 65536 + message.addr2.val * 4294967296)
  .demand {
    channel := memoryChannel
    trigger := .push
    guard message := .and ((read message).multiplicity =? 1)
      (Witgen.HintIndex.messageEq (read message).toMessage message)
    input message := pure (fromElements ((toElements (read message)).map
      Air.Flat.WitnessGeneration.Cell.witness))
  }

/-- The memory-finalize table as a flat-AIR component. -/
@[expose] def component : Air.Flat.Component (ZMod p) where
  circuit := circuit
  Assumptions := circuit.Assumptions
  generation := generation

end SP1Clean.MemoryFinalizeChip
