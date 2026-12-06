import SP1Clean.Native.Operations.PrivateHintLookup
import SP1Clean.Soundness.HintReadCoverage
import ToClean.Air.SlotCircuit

/-! # Authenticate one physical HINT_READ transfer against a private source

The destination address is public. The queue fields and the entire native row are
private. Both the lookup and the RAM constraint read the native row's new-value
cells. The final and continuing variants use SP1's original component operations.
-/

namespace SP1Clean.Export.PrivateHintRead
open Circuit Air.Flat HostHintQueue Soundness
private abbrev Fp := ZMod SP1Prime
private abbrev component := HintReadCoverage.component (p := SP1Prime)

/-- First native row cell, after the public address and the whole private queue. -/
def rowOffset (nodes bytes : Nat) := 3 + size (PrivateSource.Input nodes bytes)

/-- Number of input fields for one public layout. -/
def width (nodes bytes : Nat) (last : Bool) := rowOffset nodes bytes + (component last).width

private def nativeInput (nodes bytes : Nat) : Var HintReadWordChip.RowInput Fp :=
  varFromOffset HintReadWordChip.RowInput (rowOffset nodes bytes)

private def query (nodes bytes : Nat) (last : Bool) : Var (PrivateSource.Query nodes bytes) Fp :=
  (varFromOffset (PrivateSource.Input nodes bytes) 3, ((nativeInput nodes bytes).1.step last).word)

/-- Activate the transfer and bind all three limbs of its address to the public input. -/
private def atAddress (nodes bytes : Nat) : List (Expression Fp) :=
  let row := nativeInput nodes bytes
  let address := varFromOffset (fields 3) 0
  (row.2 - 1) :: (List.ofFn fun i : Fin 3 => row.1.address[i] - address[i])

/-- This assertion checks the actual local row arithmetic and its complete source word. -/
def circuit (nodes bytes : Nat) (last : Bool) : FormalAssertion Fp (fields (width nodes bytes last)) :=
  let c := component last
  let W := width nodes bytes last
  let localRow := SlotEnsemble.onFields W (RowConstraints.assertions c.width c.operations.constraints)
    (varFromOffset (fields c.width) (rowOffset nodes bytes))
  ((RowConstraints.assertions W (atAddress nodes bytes)).conjunction localRow).conjunction
    (SlotEnsemble.onFields W (PrivateSource.lookupCircuit nodes bytes) (query nodes bytes last))

variable {nodes bytes : Nat} {last : Bool}

/-- There are no caller-supplied assumptions on these fields. -/
theorem assumptions (cells : fields (width nodes bytes last) Fp) : (circuit nodes bytes last).Assumptions cells :=
  ⟨⟨trivial,trivial⟩,PrivateSource.lookupCircuit_assumptions _⟩

/-- The exact acceptance predicate uses the full native constraint list and the
original transfer's pointer, index, RAM value and final marker. -/
theorem spec_iff (cells : fields (width nodes bytes last) Fp) :
    let env := Environment.fromArray cells.toArray (.empty Fp)
    let c := component last
    let row : fields c.width Fp := eval env (varFromOffset (F := Fp) (fields c.width) (rowOffset nodes bytes))
    let port : PrivateSource.Query nodes bytes Fp := eval env (query nodes bytes last)
    (circuit nodes bytes last).Spec cells ↔
      ((∀ e ∈ atAddress nodes bytes, e.eval env = 0) ∧
        ∀ e ∈ c.operations.constraints, e.eval (.fromArray row.toArray (.empty Fp)) = 0) ∧
      PrivateSource.Valid port.1 ∧ PrivateSource.Contains port.1 port.2 :=
  and_congr_right fun _ => PrivateSource.lookupCircuit_spec _

private theorem decoded_query (env : Environment Fp) (nodes bytes : Nat) (last : Bool) :
    eval env (query nodes bytes last) =
      (valueFromOffset (PrivateSource.Input nodes bytes) 3 env,
        ((valueFromOffset HintReadWordChip.RowInput (rowOffset nodes bytes) env).1.step last).word) := by
  let v := nativeInput nodes bytes
  have h := eval_varFromOffset_valueFromOffset HintReadWordChip.RowInput (rowOffset nodes bytes) env
  change eval env v = _ at h
  rw [CircuitType.eval_var_provablePair] at h
  have payload := congrArg Prod.fst h
  change eval env v.1 = _ at payload
  simp only [query, CircuitType.eval_var_provablePair, eval_varFromOffset_valueFromOffset]
  apply congrArg (fun r => (_,r))
  change eval env (v.1.step last).word = _
  rw [← payload]
  cases last <;> simp only [HintReadWordChip.Inputs.step, circuit_norm]

/-- A passing active transfer's actual RAM word, pointer, index and final flag
bind to its immutable source. The node bound here depends only on public setup. -/
theorem binds (nodesFit : nodes < 2^48) (cells : fields (width nodes bytes last) Fp)
    (ok : (circuit nodes bytes last).Spec cells) :
    let env := Environment.fromArray cells.toArray (.empty Fp)
    let q := valueFromOffset (PrivateSource.Input nodes bytes) 3 env
    let row := (valueFromOffset HintReadWordChip.RowInput (rowOffset nodes bytes) env).1
    (row.step last).word.Binds (Semantics.HintQueue.ofList (PrivateSource.hints q)).1 := by
  obtain ⟨_,valid,mem⟩ := (spec_iff cells).mp ok
  rw [decoded_query] at valid mem
  exact (PrivateSource.contains_binds valid ((PrivateSource.flags valid).1.trans_lt nodesFit) mem).2

end SP1Clean.Export.PrivateHintRead
