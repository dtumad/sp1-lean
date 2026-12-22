module

public import SP1Clean.FormalModel.Contracts.Readers
import SP1Clean.Math.Word
public import SP1Clean.Circuits.Channels.Channels
public import SP1Clean.Circuits.Channels.ByteTable
import ToClean.Circuit.InteractionRecovery
public import SP1Clean.Circuits.Types.CPUState
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
import Clean.Utils.Tactics.ProvableStructDeriving

/-! # State messages and clock bounds

The enclosing chip supplies its clock and PC columns, the successor PC and the
increment to `CPUState::eval` (`crates/core/machine/src/adapter/state.rs`).
This `GeneralFormalCircuit` allocates no witness columns. On an active row it
pulls the current State and pushes the successor. The two Byte pulls check the
scaled low limb and the next eight bits of the clock. Their guarantees provide
the bounds in `Spec` for soundness. Completeness takes those bounds as input.

Ordinary instructions use `sequential`. A jump or branch can choose another
successor. The StateBump table handles carry across the low clock boundary.
-/

public section

open Clean

namespace SP1Clean.Readers.CPUState

open Circuit
open SP1Clean.Channels (stateChannel byteChannel StateMsg)

variable {p : ℕ} [Fact p.Prime]

/-- Component-wise evaluation of the canonical CPU-state row. -/
theorem eval_cols {F : Type} [FiniteField F]
    (env : Environment F) (cols : Circuits.Types.CPUState (Expression F)) :
    Eval.eval env cols =
      ({ clk_high := Eval.eval env cols.clk_high,
         clk_16_24 := Eval.eval env cols.clk_16_24,
         clk_0_16 := Eval.eval env cols.clk_0_16,
         pc := Eval.eval env cols.pc } : Circuits.Types.CPUState F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]
  rfl

theorem eval_clk0 {F : Type} [FiniteField F]
    (env : Environment F) (cols : Circuits.Types.CPUState (Expression F)) :
    (Eval.eval env cols).clk_0_16 = Expression.eval env cols.clk_0_16 := by
  rw [eval_cols]
  simp only [circuit_norm]

theorem eval_clk1 {F : Type} [FiniteField F]
    (env : Environment F) (cols : Circuits.Types.CPUState (Expression F)) :
    (Eval.eval env cols).clk_16_24 = Expression.eval env cols.clk_16_24 := by
  rw [eval_cols]
  simp only [circuit_norm]

/-- Current-state message emitted by the reader.  Shared by `main` and its exposed-channel interface. -/
@[expose, circuit_norm] def currentMsg (input : Var Inputs (ZMod p)) : StateMsg (Expression (ZMod p)) :=
  stateMsgOf input.cols

/-- Successor-state message emitted by the reader.  Shared by `main` and its exposed-channel interface. -/
@[expose, circuit_norm] def nextMsg (input : Var Inputs (ZMod p)) : StateMsg (Expression (ZMod p)) :=
  nextStateMsgOf input.cols input.next_pc input.clk_inc

/-- Typed State interactions emitted by `CPUState`, reusable by every composing chip. -/
@[expose, circuit_norm] def stateInteractions (input : Var Inputs (ZMod p)) :
    List (ChannelInteraction (stateChannel (p := p))) :=
  [stateChannel.pulledIf input.is_real (currentMsg input),
    stateChannel.pushedIf input.is_real (nextMsg input)]

/-- The exposed-channel form of `stateInteractions`. -/
@[expose] def exposedState (input : Var Inputs (ZMod p)) : List (ExposedChannel (ZMod p)) :=
  expose stateChannel (stateInteractions input)

/-- The `cols` block is an **input** (the composing chip witnesses it), so `main` witnesses nothing and
imposes the two `is_real`-gated clock byte checks (`byteChannel` gated receives, mult `-is_real`, **raw**
value — `toRaw`, padding owes nothing) plus the two State-bus interactions — `receive` the
current `(clk, cols.pc)` with `-is_real`, `send` the next `(clk + clk_inc, next_pc)` with `+is_real`. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let cols := input.cols
  -- Local, shallow `is_real` boolean gate (faithful — SP1's adapter `assert_bool(is_real)`); kept inline
  -- (`assertZero`, not `=== 0`) so it is visible to `ConstraintsHold.Shallow`, discharging the off-gate
  -- byte-pull `Requirements` without keeping `byteChannel` in `channelsWithRequirements`.
  assertZero (input.is_real * (input.is_real - 1))
  byteChannel.pullIf input.is_real
    (⟨6, (cols.clk_0_16 - 1) * (8 : ZMod p)⁻¹, Expression.const ((13 : ℕ) : ZMod p), 0⟩ :
      ByteRow (Expression (ZMod p)))
  byteChannel.pullIf input.is_real
    (⟨3, 0, cols.clk_16_24, 0⟩ : ByteRow (Expression (ZMod p)))
  -- The State bus is structural. `toAccess` ignores `assumeGuarantees`, so using the typed pull/push
  -- pair preserves exactly the extracted interaction projection.
  stateChannel.pullIf input.is_real (currentMsg input)
  stateChannel.pushIf input.is_real (nextMsg input)

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by
  elaborate_circuit_with {
    -- Channel metadata records which buses this reader touches, independently of predicate
    -- strength: the State guarantee is `True`, but the State pull still bears a guarantee and stays
    -- visible to composing circuits.
    channelsWithGuarantees := [byteChannel.toRaw, stateChannel.toRaw]
  }

@[circuit_norm] lemma channelsWithGuarantees_eq :
    (elaborated (p := p)).channelsWithGuarantees
      = ([byteChannel.toRaw, stateChannel.toRaw] : List (RawChannel (ZMod p))) := rfl
@[circuit_norm] lemma localLength_eq (x : Var Inputs (ZMod p)) :
    (elaborated (p := p)).localLength x = 0 := rfl

/-- `is_real` is binary — the precondition for the genuinely `is_real`-gated byte receives.
Discharged by the composing chip's `is_real * (is_real - 1) = 0` gate. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) : Prop := input.is_real = 0 ∨ input.is_real = 1

/-! ### `ProverData`-lifted forms

The reader remains a `GeneralFormalCircuit` so composing chips keep one uniform interface, but its
local contract is again purely structural.  Execution truth is derived globally. -/

/-- Soundness assumption, lifted to ignore `ProverData`. -/
@[expose] def AssumptionsD (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop := Assumptions input

/-- Soundness spec: the two clock bounds (Contract `Spec`, unchanged), data-ignored. -/
@[expose] def SpecD (input : Inputs (ZMod p)) (_ : unit (ZMod p)) (_ : ProverData (ZMod p)) : Prop := Spec input

/-- To construct a valid row, the prover supplies both the selector condition and the clock bounds. -/
@[expose] def ProverAssumptionsD (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  Assumptions input ∧ Spec input

theorem soundness [Fact (2 ^ 17 < p)] :
    GeneralFormalCircuit.Soundness (ZMod p) main AssumptionsD SpecD := by
  circuit_proof_start
  simp only [circuit_norm, AssumptionsD, SpecD, Spec, Assumptions, byteChannel, stateChannel]
    at h_holds h_assumptions ⊢
  obtain ⟨-, h_b1, h_b2⟩ := h_holds
  refine ⟨fun hr1 => ?_, h_assumptions⟩
  exact ⟨(byteRowSpec_range (n := 13) _ (by decide)).mp (by rw [Nat.cast_ofNat]; exact h_b1 hr1),
    ((byteRowSpec_u8range_pair _ _).mp (h_b2 hr1)).1⟩

theorem completeness [Fact (2 ^ 17 < p)] :
    GeneralFormalCircuit.Completeness (Output := unit) (ZMod p) main ProverAssumptionsD
      (fun _ _ _ => True) := by
  circuit_proof_start
  simp only [ProverAssumptionsD, Assumptions, Spec] at h_assumptions
  obtain ⟨h_bin, h_spec⟩ := h_assumptions
  simp only [circuit_norm, byteChannel, stateChannel]
  refine ⟨?_, ?_, ?_⟩
  · rcases h_bin with h | h <;> simp only [h, sub_self, mul_zero, zero_mul]
  · intro hneg
    simpa only [Nat.cast_ofNat] using (byteRowSpec_range (n := 13) _ (by decide)).mpr (h_spec hneg).1
  · intro hneg
    obtain ⟨_, hb2⟩ := h_spec hneg
    exact (byteRowSpec_u8range_pair _ _).mpr ⟨hb2, by rw [ZMod.val_zero]; norm_num⟩

/-- The native CPUState reader as a Clean `GeneralFormalCircuit`: takes the chip-owned `cols` block plus
`next_pc`/`clk_inc`/`is_real`, imposes the two `is_real`-gated clock byte checks and emits the structural
State interactions, with `Spec` the two clock bounds. -/
@[expose] def circuit [Fact (2 ^ 17 < p)] : GeneralFormalCircuit (ZMod p) Inputs unit where
  main
  elaborated
  Assumptions := AssumptionsD
  Spec := SpecD
  ProverAssumptions := ProverAssumptionsD
  ProverSpec := fun _ _ _ => True
  soundness := soundness
  completeness := completeness
  -- This is the canonical State interface for every chip that composes `CPUState`; parent circuits
  -- recover it compositionally rather than unfolding this reader again.
  exposedChannels := fun input _ => exposedState input
  exposedChannels_eq input offset := by
    preserve_tactic_target
    simp only [exposedState, stateInteractions]
    rw [Operations.exposedChannelsLawful_expose]
    simp only [main, currentMsg, nextMsg, circuit_norm,
      Channels.byteChannel_eq_stateChannel_false]
  channelsWithRequirements := []
  requirementsChannelsLawful input_var i₀ := by
    preserve_tactic_target
    change Operations.RequirementsChannelsLawful
      ([.assert _, .interact _, .interact _, .interact _, .interact _] : Operations (ZMod p))
        [byteChannel.toRaw, stateChannel.toRaw] []
    dsimp only [Operations.RequirementsChannelsLawful]
    refine ⟨by simp only [circuit_norm], ?_, ?_⟩
    · intro channel h_channel
      -- `circuit_norm`'s `or_self` collapses the trailing duplicate: a 3- not 4-way split.
      simp only [circuit_norm] at h_channel
      rcases h_channel with rfl | rfl | rfl
      · exact Or.inl List.mem_cons_self
      · exact Or.inl List.mem_cons_self
      · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
    · intro env h_constraints
      have h_bool : Expression.eval env input_var.is_real = 0 ∨
          Expression.eval env input_var.is_real = 1 := by
        apply bool_of_mul_pred
        simpa only [circuit_norm] using h_constraints.1
      rw [Operations.inChannelsOrRequirements_iff_forall_mem]
      intro interaction h_interaction
      simp only [circuit_norm] at h_interaction
      -- Two shapes only: the State pair's requirement is `True`, and the two byte pulls are
      -- `is_real`-gated so their requirement is off-gate vacuous. (The State *push* carries the
      -- unnegated multiplicity `is_real`, so it cannot go through `off_gate_vacuous`.)
      rcases h_interaction with rfl | rfl | rfl | rfl <;> right <;>
        simp only [circuit_norm, stateChannel, byteChannel]
      all_goals simpa only [circuit_norm] using h_bool

@[circuit_norm] lemma circuit_localLength [Fact (2 ^ 17 < p)] (x : Var Inputs (ZMod p)) :
    (circuit (p := p)).localLength x = 0 := rfl
@[circuit_norm] lemma channelsWithRequirements_eq [Fact (2 ^ 17 < p)] :
    (circuit (p := p)).channelsWithRequirements
      = ([] : List (RawChannel (ZMod p))) := rfl

/-- The canonical State interaction pair contributed when `CPUState` is composed as a subcircuit. -/
lemma interactionsWith_state_subcircuit [Fact (2 ^ 17 < p)]
    (input : Var Inputs (ZMod p)) (offset : ℕ) (ops : Operations (ZMod p)) :
    Operations.interactionsWith stateChannel.toRaw
        (.subcircuit ((circuit (p := p)).toSubcircuit offset input) :: ops) =
      (stateInteractions input).map ChannelInteraction.toRaw ++
        Operations.interactionsWith stateChannel.toRaw ops := by
  exact InteractionRecovery.interactionsWith_generalSubcircuit_eq_of_singleton_exposure
    (circuit (p := p))
    ⟨stateChannel.toRaw, (stateInteractions input).map ChannelInteraction.toRaw⟩ input ops rfl

end SP1Clean.Readers.CPUState
