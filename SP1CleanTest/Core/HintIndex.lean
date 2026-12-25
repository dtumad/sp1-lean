module

meta import Clean.Air.WitnessGeneration
meta import SP1Clean.Math.SP1Field
meta import SP1Clean.Native.Operations.CumulativeTables
meta import SP1Clean.Proofs.Chips.HaltChip.Formal
meta import SP1Clean.Proofs.Chips.HintReadWordChip.Populate
public import ToClean.Air.HintIndex
import SP1Clean.Native.Operations.CumulativeTables
import SP1Clean.Proofs.Chips.HintReadWordChip.Populate
public import SP1Clean.Math.SP1Field
import SP1Clean.Proofs.Chips.HaltChip.Formal
public import Clean.Air.WitnessGeneration
import SP1Clean.Proofs.Chips.HostRamAccessChip.Populate

/-! Private-index regressions: high keys, zero keys, missing keys, and duplicate rejection. -/

public section

open Clean

namespace SP1CleanTest.Core.HintIndex

open SP1Clean Air.Flat.WitnessGeneration

@[expose] def entries : List (UInt64 × Vector SP1Field 2) :=
  [(0, #v[7, 11]), (1, #v[13, 17]), (256, #v[19, 23]),
   (281474976710655, #v[29, 31]), (18446744073709551615, #v[37, 41])]

@[expose] def check : Except String Bool := do
  let prepared ← Witgen.HintIndex.prepare (Input := fields 2) entries
  let hint : ProverHint SP1Field := readNamedRows [
    ("values.index", .ofRows (prepared.index.map (·.toArray)) 1),
    ("values", .ofRows (prepared.inputs.map (·.toArray)) 2)]
  let read (key : UInt64) :=
    let input := Witgen.HintIndex.input (Input := fields 2) "values" (.const key)
    input.map fun expression => expression.eval ({ env := { get _ := 0, data := .empty SP1Field, hint } } : Ctx SP1Field)
  pure ((entries.all fun (key, value) => read key == value) &&
    [2, 255, 257, 281474976710654].all (fun key => read key == #v[0, 0]))

example : check = .ok true := by native_decide
example : (Witgen.HintIndex.prepare (F := SP1Field) (Input := fields 2)
    [(0, #v[1, 2]), (0, #v[3, 4])]).isOk = false := by native_decide

/-- Equal clocks with different word indices and equal indices at different clocks stay distinct. -/
@[expose] def checkTuples : Except String Bool := do
  let entries : List (List UInt64 × Vector SP1Field 2) :=
    [([16777217, 0], #v[7, 11]), ([16777217, 281474976710655], #v[13, 17]),
     ([281474976710655, 0], #v[19, 23]), ([18446744073709551615, 18446744073709551615], #v[29, 31])]
  let prepared ← Witgen.HintIndex.prepareKeys (Input := fields 2) entries
  let hint : ProverHint SP1Field := readNamedRows [
    ("pairs.index", .ofRows (prepared.index.map (·.toArray)) 1),
    ("pairs", .ofRows (prepared.inputs.map (·.toArray)) 2)]
  let read (keys : List UInt64) :=
    let input := Witgen.HintIndex.inputKeys (Input := fields 2) "pairs" (keys.map .const)
    input.map fun expression => expression.eval ({ env := { get _ := 0, data := .empty SP1Field, hint } } : Ctx SP1Field)
  pure ((entries.all fun (keys, value) => read keys == value) &&
    [[0, 0], [16777217, 1], [281474976710655, 281474976710655]].all
      (fun keys => read keys == #v[0, 0]))

example : checkTuples = .ok true := by native_decide
example : (Witgen.HintIndex.prepareKeys (F := SP1Field) (Input := fields 2)
    [([], #v[1, 2])]).isOk = false := by native_decide
example : (Witgen.HintIndex.prepareKeys (F := SP1Field) (Input := fields 2)
    [([1], #v[1, 2]), ([1, 2], #v[3, 4])]).isOk = false := by native_decide
example : (Witgen.HintIndex.prepareKeys (F := SP1Field) (Input := fields 2)
    [([1, 2], #v[1, 2]), ([1, 2], #v[3, 4])]).isOk = false := by native_decide

open SP1Clean in
private def wordInput (high : SP1Field) (index : ℕ) : HintReadWordChip.RowInput SP1Field :=
  let ram := HostRamAccessChip.populate ⟨0, 0, 0, 1, 0, #v[0, 0, 0, 0]⟩
    high 17 0 #v[7, 11, 13, 17]
  HintReadWordChip.populate false ram #v[8, 1, 0] (Address.ofNat index)

open SP1Clean in
private def acceptsWord (state : HintReadWordChip.State SP1Field) : Except String Bool := do
  let prepared ← Witgen.HintIndex.prepareKeys (Input := HintReadWordChip.RowInput)
    [([16777233, 0], wordInput 1 0), ([16777233, 4294967296], wordInput 1 (2 ^ 32)),
      ([33554449, 0], wordInput 2 0)]
  let name := (HintReadWordChip.circuit (p := SP1Prime) false).name
  let hint : ProverHint SP1Field := readNamedRows [
    (name ++ ".index", .ofRows (prepared.index.map (·.toArray)) 1),
    (name, .ofRows (prepared.inputs.map (·.toArray)) (size HintReadWordChip.RowInput))]
  match HintReadWordChip.generation (p := SP1Prime) false with
  | .demand mode => pure (mode.accepts
      ⟨(HintReadWordChip.stateChannel (p := SP1Prime)).name, (toElements state).toArray, 1⟩ (.empty SP1Field) hint)
  | .preallocated _ => throw "word transfers must preserve unit occurrences"

example : acceptsWord (wordInput 1 0).1.previous = .ok true := by native_decide
example : acceptsWord (wordInput 1 (2 ^ 32)).1.previous = .ok true := by native_decide
example : acceptsWord (wordInput 2 0).1.previous = .ok true := by native_decide
example : acceptsWord (wordInput 1 1).1.previous = .ok false := by native_decide
example : acceptsWord { (wordInput 1 0).1.previous with pointer := #v[9, 1, 0] } = .ok false := by native_decide
example : acceptsWord { (wordInput 1 0).1.previous with address := #v[8, 1, 0] } = .ok false := by native_decide

open SP1Clean in
private def acceptsHaltPadding (present : Bool) (code : SP1Field) : Except String Bool := do
  let prepared ← Witgen.HintIndex.prepare (Input := HaltChip.Inputs)
    (if present then [(0, (0 : HaltChip.Inputs SP1Field))] else [])
  let name := (HaltChip.circuit (p := SP1Prime)).name
  let hint : ProverHint SP1Field := readNamedRows [
    (name ++ ".index", .ofRows (prepared.index.map (·.toArray)) 1),
    (name, .ofRows (prepared.inputs.map (·.toArray)) (size HaltChip.Inputs))]
  match HaltChip.generation (p := SP1Prime) with
  | .demand mode => pure (mode.accepts ⟨(Channels.exitChannel (p := SP1Prime)).name, #[code], -1⟩ (.empty SP1Field) hint)
  | .preallocated _ => throw "legacy HALT must be optional"

/-- Absent hints must not create an extra Exit; an explicitly supplied zero row still can. -/
example : acceptsHaltPadding false 0 = .ok false ∧
    acceptsHaltPadding true 0 = .ok true ∧ acceptsHaltPadding true 1 = .ok false := by
  native_decide

open SP1Clean CumulativeBudget in
/-- Equal amounts at different source clocks use their own addition rows. A 24-bit HINT
clock cell can carry across a 16-bit radix without aliasing the adjacent clock cell. -/
private def repeatedCharges : Except String Bool := do
  let names : Names := ⟨"charges", "totals"⟩
  let write : Addition SP1Field := ⟨0, #v[0, 1, 0], row 0 1, 1⟩
  let hintA : Addition SP1Field := ⟨1, #v[65536, 0, 0], row 0 1, 1⟩
  let hintB : Addition SP1Field := ⟨1, #v[0, 1, 0], row 1 1, 1⟩
  let entries := [([0, 0, 1, 0], write), ([1, 65536, 0, 0], hintA), ([1, 0, 1, 0], hintB)]
  let prepared ← Witgen.HintIndex.prepareKeys (Input := Addition) entries
  let hint : ProverHint SP1Field := readNamedRows [
    (names.charges ++ ".index", .ofRows (prepared.index.map (·.toArray)) 1),
    (names.charges, .ofRows (prepared.inputs.map (·.toArray)) (size Addition))]
  match (additionComponent (p := SP1Prime) names).generation with
  | .demand mode =>
    let accepts (m : Charge SP1Field) := mode.accepts
      ⟨names.charges, (toElements (M := Charge) m).toArray, 1⟩ (.empty SP1Field) hint
    pure ([write, hintA, hintB].all (fun r => accepts r.receipt) &&
      !accepts ((1, #v[65536, 0, 0]), Address.ofNat 2) &&
      !accepts ((0, #v[65536, 0, 0]), Address.ofNat 1))
  | .preallocated _ => throw "clocked additions require a demand table"

example : repeatedCharges = .ok true := by native_decide

end SP1CleanTest.Core.HintIndex
