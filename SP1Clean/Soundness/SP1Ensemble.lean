module

import Std.Data.String.ToNat
public import SP1Clean.Soundness.WitnessDecode
import SP1Clean.Machine.Ledger.BalanceBridge
import SP1Clean.Machine.Ledger.InteractionProjection
public import SP1Clean.Machine.Inventory.ProviderTableId
public import SP1Clean.Proofs.Chips.ByteChip.ByteChip
public import SP1Clean.Proofs.Chips.ByteChip.RangeChip
public import SP1Clean.Proofs.Chips.ProgramProviderChip
public import SP1Clean.Proofs.Chips.MemoryProviderChip
public import SP1Clean.Proofs.Chips.MemoryFinalizeChip
public import SP1Clean.Proofs.Chips.StateBumpChip.Formal
public import SP1Clean.Proofs.Chips.MemoryBumpChip.Formal
public import SP1Clean.Proofs.Chips.HaltChip.Formal
public import SP1Clean.Proofs.Chips.SyscallInstrsChip.Formal
public import SP1Clean.FormalModel.Contracts.PublicValues
public import ToClean.Circuit.VerifierInteractions
public import Clean.Air.FlatEnsemble

/-! # The native SP1 ensemble

The instruction prefix and provider suffix share Clean's `Ensemble`.
Its registry certifies name uniqueness and channel membership. Its
`Statement` checks the table constraints and balances the public verifier
and all physical rows on those channels.

Both State and Memory have consumers that produce new records. The State
trail orders active instructions. Per-location histories use timestamp
bounds and Memory balance to relate reads to writes. Byte and Program
use finished-channel reasoning. Program authentication, boundary binding
and the meaning of individual syscalls are obligations of the enclosing
machine.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open SP1Clean
open SP1Clean.LookupAccessList
open Air.Flat
open Circuit
open Sail LeanRV64D LeanRV64D.Functions

-- `Mul` (wired into `sp1Tables`) carries `Fact (2 ^ 24 < p)`; the whole machine is stated under the
-- stronger bound with the project-standard `Fact (2 ^ 17 < p)` inferred from that bound. KoalaBear satisfies it.
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The boundary verifier

`sp1StateVerifier` is the genesis/finalization circuit: a true `pull` of the public **final** state
followed by a true `push` of the public **initial** state (SP1's bus-enforced boundary, `../sp1
record.rs eval_state` `send_state(.,pc_start,1)` + `receive_state(.,next_pc,1)`). These are exactly
the `[+1 init, -1 final]` boundary contributions the trail engine's endpoint balance consumes
(`TypedState.realDecodedStateMessages_perm`). The pull/push shape is Clean-idiomatic — it exposes the
loop-closing `[pulled final, pushed init]` pair. No witness cells (`localLength = 0`).

**W3 D5-A**: the row also pulls the twelve byte range checks over the split-limb public boundary —
per end, the two 16-bit `Range` checks (`clk_0_16`, `clk_32_48`), the `U8Range` pair
(`clk_24_32`, `clk_16_24`) in the exact public-value interaction's operand order, and the three
16-bit pc checks — so `Spec` is now
`SP1StateBoundary.LimbBounds`: every committed limb's canonicity is proved in-circuit, which is the
goodness-filter base case (the pushed initial State message is canonical by construction, with no
`InitialBoundaryFacts` premise). The pulls are ungated (the boundary row is always live, gate `1`),
matching the always-on State pair. -/
@[expose, circuit_norm] def sp1StateVerifierMain (pi : Var SP1PublicIO (ZMod p)) : Circuit (ZMod p) Unit := do
  Channels.stateChannel.pull
    ⟨pi.final_clk_high, pi.final_clk_low, pi.final_pc0, pi.final_pc1, pi.final_pc2⟩
  Channels.stateChannel.push
    ⟨pi.init_clk_high, pi.init_clk_low, pi.init_pc0, pi.init_pc1, pi.init_pc2⟩
  Channels.byteChannel.pull
    (⟨6, pi.init_clk_0_16, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.init_clk_32_48, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨3, 0, pi.init_clk_24_32, pi.init_clk_16_24⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.init_pc0, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.init_pc1, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.init_pc2, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.final_clk_0_16, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.final_clk_32_48, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨3, 0, pi.final_clk_24_32, pi.final_clk_16_24⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.final_pc0, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.final_pc1, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  Channels.byteChannel.pull
    (⟨6, pi.final_pc2, Expression.const ((16 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  -- The exit binding (halt-table wave): the verifier's row is exactly the public input
  -- (`verifier_length_zero`), so it can witness no gate cell — the pull is **ungated**. The halt
  -- table pushes the reduced `x10` word when real and the zero code when padding; balance then
  -- forces `exit_code = reduce(a0)` on halting shards and `exit_code = 0` on ordinary shards.
  Channels.exitChannel.pull (⟨pi.exit_code⟩ : Channels.ExitMsg (Expression (ZMod p)))

instance sp1StateVerifierElaborated :
    ElaboratedCircuit (ZMod p) SP1PublicIO unit sp1StateVerifierMain where
  localLength _ := 0
  output _ _ := ()
  channelsWithGuarantees :=
    [Channels.stateChannel.toRaw, Channels.byteChannel.toRaw, Channels.exitChannel.toRaw]
  channelsLawful := by
    preserve_tactic_target
    simp [circuit_norm, sp1StateVerifierMain, Channels.stateChannel, Channels.byteChannel,
      Channels.exitChannel]

omit [Fact (2 ^ 24 < p)] in
@[circuit_norm] lemma sp1StateVerifier_channelsWithGuarantees_eq :
    ((sp1StateVerifierElaborated (p := p)).channelsWithGuarantees : List (RawChannel (ZMod p)))
      = [Channels.stateChannel.toRaw, Channels.byteChannel.toRaw, Channels.exitChannel.toRaw] :=
  rfl
omit [Fact (2 ^ 24 < p)] in
@[circuit_norm] lemma sp1StateVerifier_localLength_eq (x : Var SP1PublicIO (ZMod p)) :
    (sp1StateVerifierElaborated (p := p)).localLength x = 0 := rfl

theorem sp1StateVerifier_soundness :
    GeneralFormalCircuit.Soundness (Output := unit) (ZMod p) sp1StateVerifierMain
      (fun _ _ => True) (fun pi _ _ => pi.LimbBounds) := by
  circuit_proof_start
  simp only [circuit_norm, SP1StateBoundary.LimbBounds, Channels.stateChannel,
    Channels.byteChannel, Channels.exitChannel] at h_holds ⊢
  obtain ⟨i016, i3248, ipair, ipc0, ipc1, ipc2, f016, f3248, fpair, fpc0, fpc1, fpc2⟩ := h_holds
  exact ⟨(byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact i016),
    ((byteRowSpec_u8range_pair _ _).mp ipair).2,
    ((byteRowSpec_u8range_pair _ _).mp ipair).1,
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact i3248),
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact ipc0),
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact ipc1),
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact ipc2),
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact f016),
    ((byteRowSpec_u8range_pair _ _).mp fpair).2,
    ((byteRowSpec_u8range_pair _ _).mp fpair).1,
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact f3248),
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact fpc0),
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact fpc1),
    (byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact fpc2)⟩

/-- The boundary row's prover obligation: the committed limbs really are in range (the honest
public values are produced limb-wise from genuine 48-bit clocks and pcs). -/
@[expose] def sp1StateVerifierProverAssumptions (pi : SP1PublicIO (ZMod p))
    (_data : ProverData (ZMod p)) (_ : ProverHint (ZMod p)) : Prop := pi.LimbBounds

theorem sp1StateVerifier_completeness :
    GeneralFormalCircuit.Completeness (Output := unit) (ZMod p) sp1StateVerifierMain
      sp1StateVerifierProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start
  simp only [sp1StateVerifierProverAssumptions, SP1StateBoundary.LimbBounds] at h_assumptions
  obtain ⟨i016, i1624, i2432, i3248, ipc0, ipc1, ipc2,
    f016, f1624, f2432, f3248, fpc0, fpc1, fpc2⟩ := h_assumptions
  simp only [circuit_norm, Channels.stateChannel, Channels.byteChannel, Channels.exitChannel]
  exact ⟨(byteRowSpec_u16 _).mpr i016,
    (byteRowSpec_u16 _).mpr i3248,
    (byteRowSpec_u8range_pair _ _).mpr ⟨i2432, i1624⟩,
    (byteRowSpec_u16 _).mpr ipc0,
    (byteRowSpec_u16 _).mpr ipc1,
    (byteRowSpec_u16 _).mpr ipc2,
    (byteRowSpec_u16 _).mpr f016,
    (byteRowSpec_u16 _).mpr f3248,
    (byteRowSpec_u8range_pair _ _).mpr ⟨f2432, f1624⟩,
    (byteRowSpec_u16 _).mpr fpc0,
    (byteRowSpec_u16 _).mpr fpc1,
    (byteRowSpec_u16 _).mpr fpc2⟩

/-- The SP1 boundary verifier as a `GeneralFormalCircuit`: pulls the public final state, pushes the
public initial state, range-checks every committed limb on the Byte bus (`Spec = LimbBounds`), and
exposes the loop-closing structural State pair. -/
@[expose] def sp1StateVerifier : GeneralFormalCircuit (ZMod p) SP1PublicIO unit where
  main := sp1StateVerifierMain
  elaborated := sp1StateVerifierElaborated
  Assumptions := fun _ _ => True
  Spec := fun pi _ _ => pi.LimbBounds
  ProverAssumptions := sp1StateVerifierProverAssumptions
  soundness := sp1StateVerifier_soundness
  completeness := sp1StateVerifier_completeness
  channelsWithRequirements := []
  exposedChannels := fun pi _ =>
    expose Channels.stateChannel
      [ Channels.stateChannel.pulled ⟨pi.final_clk_high, pi.final_clk_low, pi.final_pc0, pi.final_pc1, pi.final_pc2⟩,
        Channels.stateChannel.pushed ⟨pi.init_clk_high, pi.init_clk_low, pi.init_pc0, pi.init_pc1, pi.init_pc2⟩ ] ++
    expose Channels.exitChannel
      [ Channels.exitChannel.pulled (⟨pi.exit_code⟩ : Channels.ExitMsg (Expression (ZMod p))) ]
  exposedChannels_eq := by
    preserve_tactic_target
    intro pi offset
    unfold Operations.ExposedChannelsLawful
    intro exposed exposedMem
    simp only [expose, List.mem_append, List.mem_singleton] at exposedMem
    rcases exposedMem with rfl | rfl <;>
      simp only [sp1StateVerifierMain, circuit_norm,
        Channels.byteChannel_eq_stateChannel_false,
        Channels.byteChannel_eq_exitChannel_false,
        Channels.stateChannel_eq_exitChannel_false,
        Channels.exitChannel_eq_stateChannel_false]

omit [Fact (2 ^ 24 < p)] in
/-- The verifier's exact syntactic State pair, exposed without unfolding its formal-circuit record. -/
theorem sp1StateVerifierMain_stateInteractions (pi : Var SP1PublicIO (ZMod p)) (offset : ℕ) :
    ((sp1StateVerifierMain pi).operations offset).interactionsWith Channels.stateChannel.toRaw =
      [(Channels.stateChannel.pulled
        ⟨pi.final_clk_high, pi.final_clk_low, pi.final_pc0, pi.final_pc1, pi.final_pc2⟩).toRaw,
       (Channels.stateChannel.pushed
        ⟨pi.init_clk_high, pi.init_clk_low, pi.init_pc0, pi.init_pc1, pi.init_pc2⟩).toRaw] := by
  simp [sp1StateVerifierMain, circuit_norm]

omit [Fact (2 ^ 24 < p)] in
/-- The verifier's exact syntactic Exit pull — the ungated `⟨exit_code⟩` consumption the halt
table's pushes balance against. -/
theorem sp1StateVerifierMain_exitInteractions (pi : Var SP1PublicIO (ZMod p)) (offset : ℕ) :
    ((sp1StateVerifierMain pi).operations offset).interactionsWith Channels.exitChannel.toRaw =
      [(Channels.exitChannel.pulled
        (⟨pi.exit_code⟩ : Channels.ExitMsg (Expression (ZMod p)))).toRaw] := by
  simp [sp1StateVerifierMain, circuit_norm]

/-- The same boundary contract through Clean's separate, interaction-only public verifier. -/
@[expose] def sp1StateVerifierProgram : Verifier.Program (ZMod p) SP1PublicIO where
  main input := Verifier.ofInteractions ((sp1StateVerifierMain input).operations 0).interactions (by
    intro interaction member env
    simp only [sp1StateVerifierMain, circuit_norm, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [AbstractInteraction.Requirements, ChannelInteraction.toRaw,
        Channels.stateChannel, Channels.byteChannel, Channels.exitChannel, Channel.toRaw, circuit_norm])
  Spec input _ := input.LimbBounds
  soundness := by
    intro data guarantees
    let env := data.publicEnvironment
    have original : ((sp1StateVerifierMain (varFromOffset SP1PublicIO 0)).operations 0).FullGuarantees env := by
      simpa only [Operations.FullGuarantees, Verifier.ofInteractions_interactions] using guarantees
    have checked : ((sp1StateVerifierMain (varFromOffset SP1PublicIO 0)).operations 0).ConstraintsHold env := by
      simp [sp1StateVerifierMain, circuit_norm]
    exact (sp1StateVerifier.spec_of_constraintsHold 0 env (varFromOffset SP1PublicIO 0)
      trivial checked original).1

/-! ## The SP1 machine as a plain Clean `Ensemble` -/

/-- Stable cardinalities used by positional decoder and provider-partition proofs. The two complete
counts come from the role-specific neutral inventories; the intermediate constants name semantic
prefixes within the provider segment. -/
@[expose] def instructionTableCount : ℕ := InstructionChipId.count
def byteProviderTableCount : ℕ := 6
def rangeProviderTableCount : ℕ := 17
@[expose] def preprocessedProviderTableCount : ℕ := 24
@[expose] def nonBumpProviderTableCount : ℕ := 26
@[expose] def stateSilentProviderTableCount : ℕ := 27
/-- The final provider in the ordered provider registry. -/
@[expose] def syscallProviderIndex : Fin ProviderTableId.all.length :=
  ⟨stateSilentProviderTableCount + 2, by decide⟩

/-- The syscall table follows the instruction prefix in the complete witness. -/
@[expose] def syscallInstrsIndex : ℕ := instructionTableCount + syscallProviderIndex.val

def providerTableCount : ℕ := ProviderTableId.count
def ensembleTableCount : ℕ := NativeTableId.all.length

/-- The complete fixed-width realization of SP1's preprocessed Range table, ordered by width
`0, …, 16`. -/
@[expose] def sp1RangeProviderTables : List (Component (ZMod p)) :=
  RangeChip.allWidths.map RangeChip.componentFor

theorem sp1RangeProviderTables_length : (sp1RangeProviderTables (p := p)).length = 17 := by
  simp [sp1RangeProviderTables, RangeChip.allWidths]

/-- Layer-local realization of a neutral provider/boundary identity as its verified Clean table.
Unlike the identity, this map deliberately imports circuits; it remains total and contains no
instruction-routing cases. -/
@[expose] def providerTableFor : ProviderTableId → Component (ZMod p)
  | .byte .u8Range => ByteChip.U8Range.component
  | .byte .msb => ByteChip.MSB.component
  | .byte .andByte => ByteChip.AndByte.component
  | .byte .orByte => ByteChip.OrByte.component
  | .byte .xorByte => ByteChip.XorByte.component
  | .byte .ltu => ByteChip.Ltu.component
  | .range width => RangeChip.componentFor width
  | .program => ProgramProviderChip.component
  | .memoryInit => MemoryProviderChip.component
  | .memoryFinalize => MemoryFinalizeChip.component
  | .memoryBump => MemoryBumpChip.component
  | .stateBump => StateBumpChip.component
  | .halt => HaltChip.component
  | .syscallInstrs => SyscallInstrsChip.component

/-- The 30 boundary/provider tables: six Byte, 17 fixed-width Range, Program ROM, Memory
init/finalize, MemoryBump, StateBump, Halt and SyscallInstrs. Pushers prove their guarantees
in-circuit; balance supplies the consumers' Byte, Program and Memory requirements. -/
@[expose] def sp1ProviderTables : List (Component (ZMod p)) :=
  ProviderTableId.all.map (providerTableFor (p := p))

/-- The identity-derived provider list reduces to the established physical witness order. This
keeps existing position-sensitive consumers auditable without maintaining a second registry. -/
theorem sp1ProviderTables_explicit :
    sp1ProviderTables (p := p) =
      [ByteChip.U8Range.component, ByteChip.MSB.component, ByteChip.AndByte.component,
       ByteChip.OrByte.component, ByteChip.XorByte.component, ByteChip.Ltu.component] ++
        sp1RangeProviderTables ++
      [ProgramProviderChip.component, MemoryProviderChip.component,
       MemoryFinalizeChip.component, MemoryBumpChip.component,
       StateBumpChip.component, HaltChip.component, SyscallInstrsChip.component] := by
  rfl

/-- Pointwise positional coverage, including out-of-bounds provider positions. -/
@[simp] theorem sp1ProviderTables_getElem? (i : ℕ) :
    (sp1ProviderTables (p := p))[i]? =
      (ProviderTableId.all[i]?).map (providerTableFor (p := p)) := by
  simp [sp1ProviderTables]

/-- Regression guard: the boundary/provider table count (6 byte + 17 range + program + 2 memory +
2 bump + halt + syscallInstrs). -/
theorem sp1ProviderTables_length : (sp1ProviderTables (p := p)).length = 30 := by
  simp [sp1ProviderTables]

/-! ## Channel permissions

The data providers need only Byte, Program and Memory. Instructions and
StateBump can also use State. Halt and the public verifier stay within the
five core buses. Only SyscallInstrs can use the final two channels.
These are upper bounds on channel use. They place no restriction on how many
times a row uses a channel or on the multiplicity of each interaction.
-/

open SP1Clean.Channels (byteChannel stateChannel programChannel memoryChannel exitChannel)

/-- Buses available to providers before the StateBump row. -/
@[expose] def sp1DataChannels : List (RawChannel (ZMod p)) :=
  [byteChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]

/-- Buses available to an instruction chip. -/
@[expose] def sp1InstructionChannels : List (RawChannel (ZMod p)) :=
  stateChannel.toRaw :: sp1DataChannels

/-- The core buses include the exit-code handoff. -/
@[expose] def sp1CoreChannels : List (RawChannel (ZMod p)) :=
  sp1InstructionChannels ++ [exitChannel.toRaw]

omit [Fact (2 ^ 24 < p)] in
@[circuit_norm] lemma sp1CoreChannels_eq :
    sp1CoreChannels (p := p) =
      [Channels.stateChannel.toRaw, Channels.byteChannel.toRaw,
       Channels.programChannel.toRaw, Channels.memoryChannel.toRaw,
       Channels.exitChannel.toRaw] := rfl

/-- All channels declared by the native ensemble. -/
@[expose] def sp1Channels : List (RawChannel (ZMod p)) :=
  sp1CoreChannels ++ [Channels.syscallChannel.toRaw, Channels.publicValuesChannel.toRaw]

/-- The provider identity determines the buses available to the component. -/
@[expose] def providerChannels : ProviderTableId → List (RawChannel (ZMod p))
  | .syscallInstrs => sp1Channels
  | .halt => sp1CoreChannels
  | .stateBump => sp1InstructionChannels
  | _ => sp1DataChannels

private theorem instruction_channels (id : InstructionChipId) :
    (supportedChipFor (p := p) id).table.circuit.channels ⊆ sp1InstructionChannels := by
  let byte := (byteChannel (p := p)).toRaw
  let state := (stateChannel (p := p)).toRaw
  let program := (programChannel (p := p)).toRaw
  let memory := (memoryChannel (p := p)).toRaw
  cases id with
  | add | addi | addw | sub | subw | bitwise | lt
  | loadByte | loadHalf | loadWord | loadDouble
  | storeHalf | storeWord | storeDouble | mul | divRem | aluX0 =>
      change [byte, state, program, memory, state, memory] ⊆ sp1InstructionChannels (p := p)
      simp [sp1InstructionChannels, sp1DataChannels, byte, state, program, memory]
  | shiftLeft | shiftRight =>
      change [byte, state, program, memory, memory] ⊆ sp1InstructionChannels (p := p)
      simp [sp1InstructionChannels, sp1DataChannels, byte, state, program, memory]
  | jal | jalr =>
      change [byte, state, byte, byte, byte, byte, byte,
        byte, byte, byte, byte, program, memory, byte, state, memory] ⊆ _
      simp [sp1InstructionChannels, sp1DataChannels, byte, state, program, memory]
  | branch =>
      change [byte, byte, state, byte, program, memory, byte,
        byte, byte, memory] ⊆ _
      simp [sp1InstructionChannels, sp1DataChannels, byte, state, program, memory]
  | uType =>
      change [byte, state, byte, byte, byte, byte, byte,
        program, memory, state, memory] ⊆ _
      simp [sp1InstructionChannels, sp1DataChannels, byte, state, program, memory]
  | loadX0 =>
      change [byte, state, byte, byte, memory, byte, program,
        memory, state, memory] ⊆ _
      simp [sp1InstructionChannels, sp1DataChannels, byte, state, program, memory]
  | storeByte =>
      change [byte, state, byte, byte, memory, byte, program,
        memory, byte, byte, state, memory] ⊆ _
      simp [sp1InstructionChannels, sp1DataChannels, byte, state, program, memory]

/-- The four-bus bound follows from the same registry that builds the witness prefix. -/
theorem sp1Tables_instructionChannels {c : Component (ZMod p)} (hc : c ∈ sp1Tables) :
    c.circuit.channels ⊆ sp1InstructionChannels := by
  obtain ⟨chip, member, rfl⟩ := List.mem_map.mp hc
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
  exact instruction_channels id

/-- Each provider obeys its own channel bound. -/
theorem provider_channels (id : ProviderTableId) :
    (providerTableFor (p := p) id).circuit.channels ⊆ providerChannels id := by
  cases id with
  | byte op =>
      cases op <;> change [byteChannel.toRaw] ⊆ sp1DataChannels (p := p)
      all_goals simp [sp1DataChannels]
  | range width =>
      change [byteChannel.toRaw] ⊆ providerChannels (p := p) (.range width)
      simp [providerChannels, sp1DataChannels]
  | program =>
      change [programChannel.toRaw] ⊆ sp1DataChannels (p := p)
      simp [sp1DataChannels]
  | memoryInit | memoryFinalize =>
      change [memoryChannel.toRaw] ⊆ sp1DataChannels (p := p)
      simp [sp1DataChannels]
  | memoryBump =>
      change [byteChannel.toRaw, memoryChannel.toRaw, memoryChannel.toRaw] ⊆ sp1DataChannels (p := p)
      simp [sp1DataChannels]
  | stateBump =>
      change [byteChannel.toRaw, stateChannel.toRaw] ⊆ sp1InstructionChannels (p := p)
      simp [sp1InstructionChannels, sp1DataChannels]
  | halt =>
      change [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw,
        memoryChannel.toRaw, exitChannel.toRaw, memoryChannel.toRaw] ⊆ sp1CoreChannels (p := p)
      simp [sp1CoreChannels_eq]
  | syscallInstrs =>
      change [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw,
        exitChannel.toRaw, Channels.syscallChannel.toRaw, Channels.publicValuesChannel.toRaw,
        memoryChannel.toRaw] ⊆ sp1Channels (p := p)
      simp [sp1Channels, sp1CoreChannels_eq]

omit [Fact (2 ^ 24 < p)] in
theorem providerChannels_subset_instruction {id : ProviderTableId} (halt : id ≠ .halt)
    (syscall : id ≠ .syscallInstrs) :
    providerChannels (p := p) id ⊆ sp1InstructionChannels := by
  cases id <;> first
  | contradiction
  | exact List.Subset.refl _
  | exact List.subset_cons_of_subset _ (List.Subset.refl _)

/-- Every non-syscall provider stays within the core channels. -/
theorem providerTableFor_channels_subset_core_of_ne (id : ProviderTableId)
    (hne : id ≠ .syscallInstrs) :
    (providerTableFor (p := p) id).circuit.channels ⊆ sp1CoreChannels (p := p) := by
  by_cases halt : id = .halt
  · subst id
    exact provider_channels .halt
  exact List.Subset.trans (provider_channels id)
    (List.Subset.trans (providerChannels_subset_instruction halt hne) (List.subset_append_left _ _))

/-- All tables before StateBump are silent on the State channel. -/
theorem sp1ProviderTables_stateChannel_not_mem :
    ∀ component ∈ (sp1ProviderTables (p := p)).take stateSilentProviderTableCount,
      stateChannel.toRaw ∉ component.circuit.channels := by
  have earlier : ∀ id ∈ ProviderTableId.all.take stateSilentProviderTableCount,
      id ≠ .stateBump ∧ id ≠ .halt ∧ id ≠ .syscallInstrs := by decide
  intro component member used
  rw [sp1ProviderTables, ← List.map_take] at member
  obtain ⟨id, inside, rfl⟩ := List.mem_map.mp member
  have ⟨state, halt, syscall⟩ := earlier id inside
  have listed := provider_channels id used
  have bound : providerChannels (p := p) id = sp1DataChannels := by
    cases id <;> first | contradiction | rfl
  rw [bound] at listed
  simp [sp1DataChannels, circuit_norm] at listed

/-- The public verifier mentions only the core channels. -/
theorem sp1StateVerifierProgram_channels :
    (sp1StateVerifierProgram (p := p)).channels ⊆ sp1CoreChannels := by
  intro channel member
  rw [Verifier.Program.mem_channels_iff] at member
  simp only [sp1StateVerifierProgram, Verifier.Program.circuitOperations,
    Verifier.Program.operations] at member
  rw [Operations.channels, Verifier.ofInteractions_interactions] at member
  simp only [sp1StateVerifierMain, circuit_norm] at member
  simp only [sp1CoreChannels_eq, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private def instructionNames :=
  (sp1Tables (p := p)).map (fun t : Component (ZMod p) => t.circuit.name)

private def providerNames :=
  (sp1ProviderTables (p := p)).map (fun t : Component (ZMod p) => t.circuit.name)

private theorem instructionNames_nodup : (instructionNames (p := p)).Nodup :=
  of_decide_eq_true rfl

private theorem providerNames_nodup : (providerNames (p := p)).Nodup := by
  unfold providerNames sp1ProviderTables ProviderTableId.all
  simp only [List.map_append, List.nodup_append]
  refine ⟨⟨of_decide_eq_true rfl, ?_, of_decide_eq_true rfl⟩, of_decide_eq_true rfl,
    of_decide_eq_true rfl⟩
  -- Distinct widths give distinct names independently of how many widths are supported.
  simp only [List.map_map]
  refine List.Nodup.map ?_ (List.nodup_finRange 17)
  intro i j same
  exact Fin.ext (Nat.repr_injective ((String.append_right_inj "sp1.native.range.").mp same))

private theorem table_names_disjoint :
    ∀ a ∈ instructionNames (p := p), ∀ b ∈ providerNames (p := p), a ≠ b :=
  of_decide_eq_true rfl

/-- The instruction and provider inventories with the boundary verifier.
SyscallInstrs can emit on both Syscall and PublicValues. Theorems for
executions with no syscall rows establish silence separately. -/
@[expose] def sp1Ensemble : Ensemble (ZMod p) SP1PublicIO where
  tables := sp1Tables ++ sp1ProviderTables
  channels := sp1Channels
  unique_channel_names := by exact of_decide_eq_true rfl
  tables_channels := by
    intro table member
    rcases List.mem_append.mp member with member | member
    · exact List.Subset.trans (sp1Tables_instructionChannels member)
        (List.Subset.trans (List.subset_append_left _ [exitChannel.toRaw]) (List.subset_append_left _ _))
    · obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
      by_cases system : id = .syscallInstrs
      · subst id
        exact provider_channels .syscallInstrs
      exact List.Subset.trans (providerTableFor_channels_subset_core_of_ne id system)
        (List.subset_append_left _ _)
  verifier_channels := List.Subset.trans sp1StateVerifierProgram_channels (List.subset_append_left _ _)
  unique_names := by
    rw [List.map_append, List.nodup_append]
    exact ⟨instructionNames_nodup, providerNames_nodup, table_names_disjoint⟩
  verifier := sp1StateVerifierProgram

@[circuit_norm] lemma sp1Ensemble_tables :
    (sp1Ensemble (p := p)).tables = sp1Tables ++ sp1ProviderTables := rfl
@[circuit_norm] lemma sp1Ensemble_channels :
    (sp1Ensemble (p := p)).channels =
      [Channels.stateChannel.toRaw, Channels.byteChannel.toRaw,
       Channels.programChannel.toRaw, Channels.memoryChannel.toRaw,
       Channels.exitChannel.toRaw, Channels.syscallChannel.toRaw,
       Channels.publicValuesChannel.toRaw] := rfl
@[circuit_norm] lemma sp1Ensemble_verifier :
    (sp1Ensemble (p := p)).verifier = sp1StateVerifierProgram := rfl

/-! ## Physical instruction-table alignment -/

/-- The deterministic decoder's 25 descriptors align positionally with the first 25 physical
witness tables, and both evaluate with the witness's shared prover data.  This is the generic
`InstructionTablesAligned` premise needed to identify decoded-row emissions with Clean's actual table
interactions. -/
theorem witness_instructionTables_aligned
    (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    InstructionTablesAligned (supportedChips (p := p)) (witness.tables.take instructionTableCount) := by
  apply InstructionTablesAligned.of_components
  change (witness.tables.take instructionTableCount).map (·.component) = sp1Tables
  have aligned := congrArg (List.take instructionTableCount) witness.tables_map_component
  simpa only [← List.map_take, sp1Ensemble_tables,
    ← show (sp1Tables (p := p)).length = instructionTableCount from sp1Tables_length, List.take_left'] using aligned

/-- Every canonical decoded instruction row satisfies the constraints of its exact physical Clean
table row.  This is the common starting point for row-local AIR facts; downstream proofs never need
to reopen `same_circuits` or reason positionally about the full witness again. -/
theorem decodedInstructionRow_constraints
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (decoded : DecodedInstructionRow p)
    (decodedMem : decoded ∈ decodedInstructionRows (p := p) witness.tables) :
    decoded.chip.table.operations.ConstraintsHold
      (decoded.environment witness.data) := by
  apply constraints_of_mem_decodeInstructionTables witness.data
    (witness_instructionTables_aligned witness)
    (fun table member => witness.same_data table (List.mem_of_mem_take member))
  · intro table tableMem
    exact constraints table
      (List.mem_of_mem_take tableMem)
  · exact decodedMem

/-- Every physical table after the stable 25-chip prefix is one of the 30 declared provider or
boundary components. -/
theorem witness_providerTable_component_mem
    (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    ∀ table ∈ witness.tables.drop instructionTableCount,
      table.component ∈ sp1ProviderTables (p := p) := by
  intro table tableMem
  have componentMem := List.mem_map_of_mem (f := (·.component)) tableMem
  rw [List.map_drop, witness.tables_map_component] at componentMem
  exact componentMem

/-- The decoder's typed interaction list is exactly the actual interaction list of the first 25
physical witness tables. -/
theorem decodedWitnessInstructionInteractionsWith_eq_tables
    {Message : TypeMap} [ProvableType Message]
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (channel : Channel (ZMod p) Message) :
    decodedWitnessInstructionInteractionsWith witness.data witness.tables channel =
      (witness.tables.take instructionTableCount).flatMap (typedTableInteractionsWith · channel) :=
  decodedInstructionInteractionsWith_eq_tables witness.data channel
    (witness_instructionTables_aligned witness)

/-- Exact typed partition of the ensemble interaction list into verifier boundary, decoded
instruction rows, and the 30 provider/boundary tables. -/
theorem typedEnsembleInteractionsWith_partition
    {Message : TypeMap} [ProvableType Message]
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (channel : Channel (ZMod p) Message) :
    typedEnsembleInteractionsWith witness channel =
      typedInteractionValuesWith (sp1Ensemble (p := p)).verifierOperations channel
          witness.data.publicEnvironment ++
        decodedWitnessInstructionInteractionsWith witness.data witness.tables channel ++
          (witness.tables.drop instructionTableCount).flatMap (typedTableInteractionsWith · channel) := by
  rw [decodedWitnessInstructionInteractionsWith_eq_tables]
  unfold typedEnsembleInteractionsWith
  rw [List.append_assoc, ← List.flatMap_append, List.take_append_drop]

/-- A silent provider prefix contributes no interactions. Dropping just those
tables preserves the order and multiplicities of the entire remaining ledger. -/
theorem providerInteractions_eq_suffix
    {Message : TypeMap} [ProvableType Message]
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (channel : Channel (ZMod p) Message) (n : ℕ)
    (silent : ∀ component ∈ (sp1ProviderTables (p := p)).take n,
      channel.toRaw ∉ component.circuit.channels) :
    (witness.tables.drop instructionTableCount).flatMap (typedTableInteractionsWith · channel) =
      (witness.tables.drop (instructionTableCount + n)).flatMap
        (typedTableInteractionsWith · channel) := by
  have noMessages : ((witness.tables.drop instructionTableCount).take n).flatMap
      (typedTableInteractionsWith · channel) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro table member
    apply List.map_eq_nil_iff.mp
    rw [typedTableInteractionsWith_raw]
    apply Table.interactionsWith_nil_of_channel_not_mem
    apply silent
    have mapped := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
    rw [List.map_take, List.map_drop, witness.tables_map_component] at mapped
    exact mapped
  have split := congrArg (List.flatMap (typedTableInteractionsWith · channel))
    (List.take_append_drop n (witness.tables.drop instructionTableCount))
  rw [List.flatMap_append, noMessages, List.nil_append, List.drop_drop] at split
  exact split.symm

/-- Clean balance transported to the proof-carrying typed interaction view. -/
theorem typedInteractions_balanced
    {Message : TypeMap} [ProvableType Message]
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (balanced : witness.BalancedChannels) (channel : Channel (ZMod p) Message)
    (channelMem : channel.toRaw ∈ (sp1Ensemble (p := p)).channels) :
    BalancedInteractions
      ((typedEnsembleInteractionsWith witness channel).map TypedInteraction.raw) := by
  rw [typedEnsembleInteractionsWith_raw]
  exact balanced channel.toRaw channelMem

end SP1Clean.Soundness
