module

public import ToClean.Air.GuardedDemandTable
public import ToClean.Air.ComponentOutput
public import ToClean.Circuit.Guarded

/-! # Decoded outputs of honestly generated guarded rows

The generator runs the same local witness programs at every activity bit. If the original
input satisfies the child's prover assumptions, its generated output obeys the child spec
even on padding. Arbitrary inactive AIR rows retain their ordinary guarded semantics.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.Component
open Circuit
variable {F : Type} [FiniteField F]

/-- Clean's row builder executes all local witnesses with exactly the supplied data and hint. -/
theorem buildRow_usesLocalWitnesses (c : Component F) (input : c.Input F) (data : ProverData F) (hint : ProverHint F) :
    (ProverEnvironment.fromArray (c.buildRow input data hint) data hint).UsesLocalWitnesses
      (size c.Input) c.rowOperations := by
  let iv := varFromOffset c.Input (F := F) 0
  have computed (env env' : ProverEnvironment F) : (c.circuit.main iv).ComputableWitnesses (size c.Input) env env' :=
    FormalCircuitBase.computableWitnesses'_onlyAccessedBelow (circuit := c.circuit.base)
      (ProvableType.onlyAccessedBelow_varFromOffset_zero c.Input env env')
  have h := Circuit.witgen_usesLocalWitnesses (c.circuit.main iv) data hint (toElements input).toArray (by simpa using computed)
  simpa only [buildRow,iv,rowOperations,Vector.size_toArray] using h

/-- Reading a generated output at any evaluator recovers the child circuit's prover
postcondition, including facts about internal witness cells outside the input prefix. -/
theorem buildRow_proverSpec (c : Component F) (input : c.Input F) (data evaluation : ProverData F) (hint : ProverHint F)
    (assumptions : c.circuit.ProverAssumptions input data hint) :
    c.circuit.ProverSpec input (c.rowOutput (.fromArray (c.buildRow input data hint) evaluation)) hint := by
  let v := varFromOffset c.Input (F := F) 0
  let env := ProverEnvironment.fromArray (c.buildRow input data hint) data hint
  have generated := c.buildRow_usesLocalWitnesses input data hint
  have honest := env.can_replace_usesLocalWitnessesCompleteness (c.circuit.subcircuitsConsistent v (size c.Input)) generated
  have decoded : Eval.eval env v = input := by
    rw [show v = varFromOffset c.Input 0 from rfl,ProvableType.Clean.eval_varFromOffset_prover]
    exact c.rowInput_buildRow input data data hint
  have result := (c.circuit.completeness (size c.Input) env v honest input decoded assumptions).2
  rw [c.rowOutput_congr (env := .fromArray (c.buildRow input data hint) evaluation)
    (env' := .fromArray (c.buildRow input data hint) data) rfl,c.rowOutput_eq]
  simp only [CircuitType.eval_var_prover_to_verifier] at result
  rw [← c.circuit.elaborated.output_eq] at result
  simpa only [env, v, ProverEnvironment.fromArray, Environment.fromArray,
    FormalCircuitBase.output, ← c.circuit.elaborated.output_eq] using result

end Clean.Air.Flat.Component

namespace Clean.Circuit.Guarded
open Circuit
variable {F : Type} [FiniteField F] {I O : TypeMap} [ProvableType I] [ProvableType O]

/-- A generated child output is authentic at any activity when the original child's
assumptions hold. Both raw and guarded circuits use the same physical witness offsets. -/
theorem generated_child_spec (provider : GeneralFormalCircuit F I O) (supported : Supported provider)
    (input : Var (ProvablePair I field) F) (offset : ℕ) (env : ProverEnvironment F)
    (honest : env.UsesLocalWitnesses offset ((main provider supported input).operations offset))
    (prover : provider.ProverAssumptions (eval env.toEnvironment input.1) env.data env.hint)
    (assumed : provider.Assumptions (eval env.toEnvironment input.1) env.data) :
    provider.Spec (eval env.toEnvironment input.1) (eval env.toEnvironment (provider.output input.1 offset)) env.data := by
  have child : env.UsesLocalWitnesses offset ((provider.main input.1).operations offset) := by
    rw [ProverEnvironment.usesLocalWitnesses_iff_flat,main_toFlat] at honest
    rw [ProverEnvironment.usesLocalWitnesses_iff_flat]
    apply (env.usesLocalWitnessesFlat_guard input.2 _ offset).mp
    exact honest.2
  have valid := provider.constraintsHold_of_usesLocalWitnesses offset env input.1 child (by
    rwa [CircuitType.eval_var_prover_to_verifier])
  exact (provider.spec_of_constraintsHold offset env.toEnvironment input.1 assumed valid.1 valid.2).1

end Clean.Circuit.Guarded

namespace Clean.Air.Flat.Table
open Circuit
variable {F : Type} [FiniteField F]

/-- Identify the ledger of a demand table from its actual generated rows, including outputs
that use local witness cells outside the input prefix. -/
theorem ofInputs_built_ledger (c : Component F) (inputs : List (c.Input F)) (data : ProverData F)
    (bound demand) (channel : RawChannel F) (values : c.Input F → List (Interaction F))
    (point : ∀ input ∈ inputs, let committed := c.inputData inputs data
      c.operations.interactionValuesWith channel (.fromArray (c.buildRow input committed (.empty _)) committed) =
        values input) :
    (ofInputs c inputs data bound demand).interactionsWith channel = inputs.flatMap values := by
  unfold ofInputs
  rw [build_interactions]
  exact List.flatMap_congr point

end Clean.Air.Flat.Table
