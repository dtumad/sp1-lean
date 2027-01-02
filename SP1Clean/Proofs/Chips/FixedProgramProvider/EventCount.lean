module

public import SP1Clean.Proofs.Chips.FixedProgramProvider.Preprocessed
public import ToClean.Air.WeightedCounter
public import ToClean.Air.EnsembleRelabel
import ToClean.Circuit.InteractionRecovery

/-! # Counting all fetches from the fixed Program ROM

Each ROM row adds its existing Program multiplicity to a scalar budget. The fixed row
data, empty-image check, multiplicity cell and Program request routing are shared with
the original component. Different occurrences of the same instruction contribute their
actual weights, including padding rows of weight zero.
-/

public section

open Clean

namespace SP1Clean.FixedProgramProvider.EventCount

open Circuit Air.Flat Semantics

variable {p : ℕ} [Fact p.Prime]

/-- Every weighted Program emission contributes its exact multiplicity to the counter. -/
@[expose] def main (name : String) (image : ProgramImage) (input : Var Preprocessed.Input (ZMod p)) :
    Circuit (ZMod p) Unit := do
  let _ ← Preprocessed.circuit image input
  WeightedCounter.contribute name .push input.2

/-- Record the counted emission while retaining the ROM's full semantic interface. -/
@[expose] def circuit (name : String) (image : ProgramImage) :
    GeneralFormalCircuit (ZMod p) Preprocessed.Input unit where
  name := (Preprocessed.circuit (p := p) image).name
  main := main name image
  Assumptions := (Preprocessed.circuit image).Assumptions
  Spec := (Preprocessed.circuit image).Spec
  ProverAssumptions := (Preprocessed.circuit image).ProverAssumptions
  ProverSpec := (Preprocessed.circuit image).ProverSpec
  channelsWithRequirements := (Preprocessed.circuit image).channelsWithRequirements ++ [WeightedCounter.channel (ZMod p) name]
  soundness := by
    circuit_proof_start [main,WeightedCounter.channel]
    exact ⟨h_holds.1 h_assumptions,h_assumptions,trivial⟩
  completeness := by
    circuit_proof_start [main,WeightedCounter.channel]
    exact ⟨⟨h_assumptions,fun _ => trivial⟩,(h_env h_assumptions).2⟩

/-- The same preallocated rows and fixed input authentication as the installed Program provider. -/
@[expose] def component [Fact (2 ^ 17 < p)] (name : String) (image : ProgramImage) : Component (ZMod p) where
  circuit := circuit name image
  generation := .preallocated (Preprocessed.generation image)
  Assumptions := (Preprocessed.component image).Assumptions
  circuit_assumptions_of_assumptions := (Preprocessed.component image).circuit_assumptions_of_assumptions

/-- The ROM contributes on exactly its original Program channel and the counter. -/
theorem channels (name : String) (image : ProgramImage) : (circuit (p := p) name image).channels =
    [Channels.programChannel.toRaw,WeightedCounter.channel (ZMod p) name] := by
  change _ ++ ((Preprocessed.circuit image).channelsWithRequirements ++ _) = _
  rw [Preprocessed.circuit_requirements]
  change (Preprocessed.circuit image).channelsWithGuarantees ++ _ = _
  rw [Preprocessed.circuit_guarantees,List.nil_append]
  rfl

open Classical in
private theorem row_ledger (name : String) (image : ProgramImage)
    (input : Var Preprocessed.Input (ZMod p)) (offset : ℕ) (selected : RawChannel (ZMod p)) :
    (((circuit name image).main input).operations offset).interactionsWith selected =
      (((Preprocessed.circuit image).main input).operations offset).interactionsWith selected ++
        (if WeightedCounter.channel (ZMod p) name = selected then
          [WeightedCounter.symbolic name .push input.2]
        else []) := by
  simp only [circuit,main,circuit_norm,GeneralFormalCircuit.toSubcircuit,GeneralFormalCircuit.toWithHint,
    GeneralFormalCircuit.WithHint.toSubcircuit,Operations.toNested_toFlat,Operations.interactionsWith,
    List.filter_append,List.filter_cons,List.filter_nil,WeightedCounter.symbolic]

private theorem read_count {F : Type} [FiniteField F] (M : TypeMap) [ProvableType M] (env : Environment F) :
    env (varFromOffset (ProvablePair M field) (F := F) 0).2 = (valueFromOffset (ProvablePair M field) 0 env).2 := by
  have coords := eval_varFromOffset_valueFromOffset (F := F) (ProvablePair M field) 0 env
  simp only [CircuitType.eval_provablePair_dispatch,CircuitType.eval_expr] at coords
  exact congrArg (fun r : M F × F => r.2) coords

variable [Fact (2 ^ 17 < p)]

/-- Only the scalar accounting ledger changes. Every original occurrence stays at its
own physical position with the same payload, direction and multiplicity. -/
theorem retained (name : String) (image : ProgramImage) (ch : RawChannel (ZMod p))
    (other : ch ≠ WeightedCounter.channel (ZMod p) name) :
    (component name image).operations.interactionsWith ch =
      (Preprocessed.component image).operations.interactionsWith ch := by
  rw [Component.interactionsWith_eq,Component.interactionsWith_eq]
  let input := varFromOffset Preprocessed.Input (F := ZMod p) 0
  change (((circuit name image).main input).operations (size Preprocessed.Input)).interactionsWith ch =
    (((Preprocessed.circuit image).main input).operations (size Preprocessed.Input)).interactionsWith ch
  rw [row_ledger,ite_eq_right (Ne.symm other),List.append_nil]

/-- The new occurrence reads the same field count as the fixed Program emission. -/
theorem added (name : String) (image : ProgramImage)
    (fresh : WeightedCounter.channel (ZMod p) name ≠ Channels.programChannel.toRaw)
    (env : Environment (ZMod p)) :
    (component name image).operations.interactionValuesWith (WeightedCounter.channel (ZMod p) name) env =
      [WeightedCounter.occurrence name .push (valueFromOffset Preprocessed.Input 0 env).2] := by
  let ch := WeightedCounter.channel (ZMod p) name
  let input := varFromOffset Preprocessed.Input (F := ZMod p) 0
  have silent : ch ∉ (Preprocessed.circuit image).channels := by
    simpa only [Preprocessed.circuit_channels,List.mem_singleton] using fresh
  have quiet := InteractionRecovery.interactionsWith_main_eq_nil (Preprocessed.circuit image).base ch input
    (size Preprocessed.Input) silent
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((((circuit name image).main input).operations (size Preprocessed.Input)).interactionsWith ch).map _ = _
  rw [row_ledger,quiet,List.nil_append,ite_eq_left rfl,List.map_singleton]
  rw [WeightedCounter.eval_symbolic]
  exact congrArg (fun count => [WeightedCounter.occurrence name .push count]) (read_count Channels.ProgramMsg env)

/-- Physical inputs and both local constraint systems are shared with the original ROM.
This equivalence transports witnesses in either direction on all previously registered channels. -/
theorem sameRows (name : String) (image : ProgramImage) :
    Component.SameRows (fun ch => ch ≠ WeightedCounter.channel (ZMod p) name)
      (component name image) (Preprocessed.component image) where
  name := rfl
  width := by rfl
  fixed := rfl
  constraints := by
    rw [Component.constraints_eq,Component.constraints_eq]
    let input := varFromOffset Preprocessed.Input (F := ZMod p) 0
    change (((circuit name image).main input).operations (size Preprocessed.Input)).constraints =
      (((Preprocessed.circuit image).main input).operations (size Preprocessed.Input)).constraints
    simp only [circuit,main,circuit_norm,GeneralFormalCircuit.toSubcircuit,GeneralFormalCircuit.toWithHint,
      GeneralFormalCircuit.WithHint.toSubcircuit,Operations.toNested_toFlat,List.append_nil]
  lookups := by
    rw [Component.lookups_eq,Component.lookups_eq]
    let input := varFromOffset Preprocessed.Input (F := ZMod p) 0
    change (((circuit name image).main input).operations (size Preprocessed.Input)).lookups =
      (((Preprocessed.circuit image).main input).operations (size Preprocessed.Input)).lookups
    simp only [circuit,main,circuit_norm,GeneralFormalCircuit.toSubcircuit,GeneralFormalCircuit.toWithHint,
      GeneralFormalCircuit.WithHint.toSubcircuit,Operations.toNested_toFlat,List.append_nil]
  interactions := retained name image

/-- Each counter addition is the signed weight read from the original physical Program
occurrence, in the same row environment on the same committed cells. -/
theorem added_program_weight (name : String) (image : ProgramImage)
    (fresh : WeightedCounter.channel (ZMod p) name ≠ Channels.programChannel.toRaw) (env : Environment (ZMod p)) :
    (component name image).operations.interactionValuesWith (WeightedCounter.channel (ZMod p) name) env =
      ((Preprocessed.component image).operations.interactionValuesWith Channels.programChannel.toRaw env).map
        (fun i => WeightedCounter.occurrence name .push i.signedMult) := by
  rw [added name image fresh,Preprocessed.program_emission]
  simp only [List.map_singleton,Interaction.signedMult,Channel.pushedIfValue,Component.rowInput]
  rfl

end SP1Clean.FixedProgramProvider.EventCount
