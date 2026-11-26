import SP1Clean.Proofs.Completeness.MixedInstructionTables
import SP1Clean.Soundness.Grounding.ALUTypeChips
import SP1Clean.Soundness.Grounding.RTypeChips
import SP1Clean.Soundness.Grounding.JTypeChips
import SP1Clean.Soundness.Grounding.ControlFlowChips

/-! # Decoding the architectural fields of generated instruction rows -/

namespace SP1Clean.TraceGen.GeneratedInstructionView
open Circuit Air.Flat Channels Soundness Machine Semantics
private abbrev F := ZMod SP1Prime
private abbrev installed := ProtectedOrdinaryReceipt.component (p := SP1Prime)

/-- Register adapter columns filled directly from each routed instruction event. -/
def eventAdapter : (id : InstructionChipId) → id.Event → Trace.AdapterView F
  | .add | .sub | .subw | .mul | .divRem => fun e => (rTypeReaderCols e).toAdapterView
  | .addi | .jalr | .branch => fun e => (iTypeReaderCols e).toAdapterView
  | .addw | .bitwise | .lt | .shiftLeft | .shiftRight | .aluX0 => fun e => (aluTypeReaderCols e).toAdapterView
  | .jal | .uType => fun e => (jTypeReaderCols e).toAdapterView
  | .loadByte | .loadHalf | .loadWord | .loadDouble | .loadX0 | .storeByte | .storeHalf | .storeWord | .storeDouble =>
    fun e => (iTypeReaderCols e.toITypeEvent).toAdapterView

/-- The normalized view of a register-only instruction reads its state and adapter from the
evaluated original input. The chip's existing projection equations keep its circuit folded. -/
local macro "registerView " chip:ident : tactic => do
  let name := chip.getId.toString
  let input := Lean.mkIdent ((Lean.Name.mkSimple (name.capitalize ++ "Chip")) ++ `Inputs)
  let view := Lean.mkIdent (.mkSimple (name ++ "ViewOf"))
  let state := Lean.mkIdent (.mkSimple (name ++ "ViewOf_state"))
  let adapter := Lean.mkIdent (.mkSimple (name ++ "ViewOf_adapter"))
  let decoded := Lean.mkIdent `decoded
  `(tactic| (
    change valueFromOffset $input 0 _ = _ at $decoded:ident
    change ($view _).state = _ ∧ ($view _).adapter = _
    simp only [$state:ident, $adapter:ident, eval_varFromOffset_valueFromOffset, $decoded:ident]
    exact ⟨rfl, rfl⟩))

/-- Each RAM row's state and register reader project directly from the committed inputs. -/
local macro "memoryView " input:term : tactic => do
  let decoded := Lean.mkIdent `decoded
  `(tactic| (
    change (valueFromOffset $input 0 _).state = _ ∧ (valueFromOffset $input 0 _).adapter.toAdapterView = _
    change valueFromOffset $input 0 _ = _ at $decoded:ident
    rw [$decoded:ident]
    exact ⟨rfl, rfl⟩))

/-- The committed active input of every supported chip fixes its decoded clock, PC and
complete register reader independently of any appended circuit columns. -/
theorem of_cells (id : InstructionChipId) (event : id.Event) (data : ProverData F) (cells : Array F)
    (decoded : (installed id).rowInput (Environment.fromArray cells data) = InstalledInstructionTables.activeInput id event) :
    let view := ((supportedChipFor id).decodeRow data cells).view
    let routed : RoutedEvent := ⟨id, event⟩
    view.state = cpuStateCols routed.clock routed.pc ∧ view.adapter = eventAdapter id event := by
  dsimp only
  cases id with
  | add => registerView add
  | addi => registerView addi
  | addw => registerView addw
  | sub => registerView sub
  | subw => registerView subw
  | bitwise => registerView bitwise
  | lt => registerView lt
  | shiftLeft => registerView shiftLeft
  | shiftRight => registerView shiftRight
  | jal => registerView jal
  | jalr => registerView jalr
  | branch => registerView branch
  | uType => registerView uType
  | mul => registerView mul
  | divRem => registerView divRem
  | aluX0 => registerView aluX0
  | loadByte => memoryView LoadByteChip.Inputs
  | loadHalf => memoryView LoadHalfChip.Inputs
  | loadWord => memoryView LoadWordChip.Inputs
  | loadDouble => memoryView LoadDoubleChip.Inputs
  | loadX0 => memoryView LoadX0Chip.Inputs
  | storeByte => memoryView StoreByteChip.Inputs
  | storeHalf => memoryView StoreHalfChip.Inputs
  | storeWord => memoryView StoreWordChip.Inputs
  | storeDouble => memoryView StoreDoubleChip.Inputs

end SP1Clean.TraceGen.GeneratedInstructionView
