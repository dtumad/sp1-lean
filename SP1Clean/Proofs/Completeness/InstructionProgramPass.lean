import SP1Clean.Proofs.Completeness.InstructionProgram
import SP1Clean.Proofs.Completeness.InstalledProgramFetches
import SP1Clean.Soundness.Grounding.ITypeChips
import SP1Clean.Soundness.Grounding.ALUTypeChips
import SP1Clean.Soundness.Grounding.RTypeChips
import SP1Clean.Soundness.Grounding.ControlFlowChips
import SP1Clean.Soundness.Grounding.JTypeChips
import SP1Clean.Alignment.Chips.AddChip.Contracts
import SP1Clean.Alignment.Chips.SubChip.Contracts

/-! # State and operand projections of generated instruction Program pulls

The instruction view reads the state and operand columns exposed by its registered
circuit. The chip contracts identify their input copies in every generated row.
-/

namespace SP1Clean.TraceGen.InstructionProgram
open Circuit Air.Flat Soundness Channels InstalledInstructionTables
private abbrev F := ZMod SP1Prime
private abbrev installed := ProtectedOrdinaryReceipt.component (p := SP1Prime)

/-- The committed PC and operand columns carried by the individual chip inputs. -/
def inputParts : (id : InstructionChipId) → (installed id).Input F → Vector F 3 × Trace.AdapterView F
  | .add, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .addi, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .addw, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .sub, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .subw, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .bitwise, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .lt, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .shiftLeft, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .shiftRight, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .jal, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .jalr, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .branch, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .uType, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .loadByte, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .loadHalf, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .loadWord, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .loadDouble, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .loadX0, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .storeByte, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .storeHalf, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .storeWord, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .storeDouble, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .mul, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .divRem, r => ⟨r.state.pc,r.adapter.toAdapterView⟩
  | .aluX0, r => ⟨r.state.pc,r.adapter.toAdapterView⟩

private theorem sub_state (env : Environment F) :
    (({ circuit := SubChip.circuit (p := SP1Prime), Assumptions := (SubChip.circuit (p := SP1Prime)).Assumptions, generation := SubChip.generation } : Component F).rowInput env).state =
      (({ circuit := SubChip.circuit (p := SP1Prime), Assumptions := (SubChip.circuit (p := SP1Prime)).Assumptions, generation := SubChip.generation } : Component F).rowOutput env).state := by
  have inputEq : Eval.eval env (varFromOffset SubChip.Inputs 0) =
      (({ circuit := SubChip.circuit (p := SP1Prime), Assumptions := (SubChip.circuit (p := SP1Prime)).Assumptions, generation := SubChip.generation } : Component F).rowInput env) :=
    eval_varFromOffset_valueFromOffset SubChip.Inputs 0 env
  have outputEq : Eval.eval env
      ((SubChip.circuit (p := SP1Prime)).output (varFromOffset SubChip.Inputs 0)
        (size SubChip.Inputs)) =
      (({ circuit := SubChip.circuit (p := SP1Prime), Assumptions := (SubChip.circuit (p := SP1Prime)).Assumptions, generation := SubChip.generation } : Component F).rowOutput env) := by
    simp only [Component.rowOutput, circuit_norm]
  rw [← inputEq, ← outputEq]
  simp only [SubChip.circuit, circuit_norm]

private noncomputable def physicalView (id : InstructionChipId) (env : Environment F) :=
  let chip := supportedChipFor (p := SP1Prime) id
  chip.kind.view ((installed id).rowInput env) (chip.table.rowOutput env)

local macro "passProgramParts " stateFact:term ", " adapterFact:term : tactic =>
  `(tactic| (
    have state := $stateFact
    have adapter := $adapterFact
    rw [eval_varFromOffset_valueFromOffset] at state adapter
    exact Prod.ext (congrArg Circuits.Types.CPUState.pc state) adapter))

/-- The complete view selected by every registered ordinary circuit uses the PC and operand
columns of its own input row. -/
private theorem physical_parts (id : InstructionChipId) (env : Environment F) :
    ((physicalView id env).state.pc,(physicalView id env).adapter) = inputParts id ((installed id).rowInput env) := by
  cases id
  case add =>
    apply Prod.ext
    · exact congrArg Circuits.Types.CPUState.pc (AddChip.inputOutputState env).symm
    · exact congrArg Circuits.Types.RTypeReader.toAdapterView (AddChip.inputOutputAdapter env).symm
  case addi => passProgramParts addiViewOf_state env, addiViewOf_adapter env
  case addw => passProgramParts addwViewOf_state env, addwViewOf_adapter env
  case sub =>
    apply Prod.ext
    · exact congrArg Circuits.Types.CPUState.pc (sub_state env).symm
    · exact congrArg Circuits.Types.RTypeReader.toAdapterView (SubChip.inputOutputAdapter env).symm
  case subw => passProgramParts subwViewOf_state env, subwViewOf_adapter env
  case bitwise => passProgramParts bitwiseViewOf_state env, bitwiseViewOf_adapter env
  case lt => passProgramParts ltViewOf_state env, ltViewOf_adapter env
  case shiftLeft => passProgramParts shiftLeftViewOf_state env, shiftLeftViewOf_adapter env
  case shiftRight => passProgramParts shiftRightViewOf_state env, shiftRightViewOf_adapter env
  case jal => passProgramParts jalViewOf_state env, jalViewOf_adapter env
  case jalr => passProgramParts jalrViewOf_state env, jalrViewOf_adapter env
  case branch => passProgramParts branchViewOf_state env, branchViewOf_adapter env
  case uType => passProgramParts uTypeViewOf_state env, uTypeViewOf_adapter env
  case loadByte => rfl
  case loadHalf => rfl
  case loadWord => rfl
  case loadDouble => rfl
  case loadX0 => rfl
  case storeByte => rfl
  case storeHalf => rfl
  case storeWord => rfl
  case storeDouble => rfl
  case mul => passProgramParts mulViewOf_state env, mulViewOf_adapter env
  case divRem => passProgramParts divRemViewOf_state env, divRemViewOf_adapter env
  case aluX0 => passProgramParts aluX0ViewOf_state env, aluX0ViewOf_adapter env

/-- On the generated row the entire PC and operand part matches the family's packed event. -/
theorem active_parts (id : InstructionChipId) (e : id.Event) (data evaluation : ProverData F) (hint : ProverHint F) :
    let view := ((supportedChipFor id).decodeRow evaluation ((installed id).buildRow (activeInput id e) data hint)).view
    (view.state.pc,view.adapter) = ((fields id e).pc,(fields id e).adapter) := by
  let env := Environment.fromArray ((installed id).buildRow (activeInput id e) data hint) evaluation
  change ((physicalView id env).state.pc,(physicalView id env).adapter) = _
  rw [physical_parts]
  rw [show (installed id).rowInput env = activeInput id e from (installed id).rowInput_buildRow ..]
  cases id <;> rfl

end SP1Clean.TraceGen.InstructionProgram
