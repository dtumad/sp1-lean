module

public import SP1Clean.Native.Operations.PrivateHintLookup
public import SP1Clean.Native.Operations.PrivateHintNodes
public import SP1Clean.Proofs.Chips.HostHintReadChip.Guarded
public import SP1Clean.Soundness.HintReadCoverage
public import ToClean.Air.SlotCircuit

/-! # Authenticate one physical HINT_READ transfer against a private source

The destination address is public. The queue fields and the entire native row are
private. Both the lookup and the RAM constraint read the native row's new-value
cells. The final and continuing variants use SP1's original component operations.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateHintRead
open Circuit Air.Flat HostHintQueue Soundness

/-- First native row cell, after the public address and the whole private queue. -/
@[expose] def rowOffset (nodes bytes : Nat) := 3 + size (PrivateSource.Input nodes bytes)

/-- Number of input fields for one public layout. -/
def width (nodes bytes : Nat) (last : Bool) := rowOffset nodes bytes + (HintReadCoverage.component (p := SP1Prime) last).width

/-- The transfer input starts immediately after the private queue. -/
@[expose] def nativeInput (nodes bytes : Nat) : Var HintReadWordChip.RowInput SP1Field :=
  varFromOffset HintReadWordChip.RowInput (rowOffset nodes bytes)

/-- The complete queue and the actual word selected by this transfer. -/
@[expose] def query (nodes bytes : Nat) (last : Bool) : Var (PrivateSource.Query nodes bytes) SP1Field :=
  (varFromOffset (PrivateSource.Input nodes bytes) 3, ((nativeInput nodes bytes).1.step last).word)

/-- Activate the transfer and bind all three limbs of its address to the public input. -/
@[expose] def atAddress (nodes bytes : Nat) : List (Expression SP1Field) :=
  let row := nativeInput nodes bytes
  let address := varFromOffset (fields 3) 0
  (row.2 - 1) :: (List.ofFn fun i : Fin 3 => row.1.address[i] - address[i])

private def transfer (nodes bytes W : Nat) (last : Bool) : FormalAssertion SP1Field (fields W) :=
  let c := HintReadCoverage.component (p := SP1Prime) last
  let localRow := SlotEnsemble.onFields W (RowConstraints.assertions c.width c.operations.constraints)
    (varFromOffset (fields c.width) (rowOffset nodes bytes))
  ((RowConstraints.assertions W (atAddress nodes bytes)).conjunction localRow).conjunction
    (SlotEnsemble.onFields W (PrivateSource.lookupCircuit nodes bytes) (query nodes bytes last))

/-- Check the actual local row arithmetic and its complete source word. -/
def circuit (nodes bytes : Nat) (last : Bool) : FormalAssertion SP1Field (fields (width nodes bytes last)) :=
  transfer nodes bytes (width nodes bytes last) last

variable {nodes bytes : Nat} {last : Bool}

/-- There are no caller-supplied assumptions on these fields. -/
theorem assumptions (cells : fields (width nodes bytes last) SP1Field) : (circuit nodes bytes last).Assumptions cells :=
  ⟨⟨trivial,trivial⟩,PrivateSource.lookupCircuit_assumptions _⟩

/-- The exact acceptance predicate uses the full native constraint list and the
original transfer's pointer, index, RAM value and final marker. -/
theorem spec_iff (cells : fields (width nodes bytes last) SP1Field) :
    let env := Environment.fromArray cells.toArray (.empty SP1Field)
    let c := HintReadCoverage.component (p := SP1Prime) last
    let row : fields c.width SP1Field := eval env (varFromOffset (F := SP1Field) (fields c.width) (rowOffset nodes bytes))
    let port : PrivateSource.Query nodes bytes SP1Field := eval env (query nodes bytes last)
    (circuit nodes bytes last).Spec cells ↔
      ((∀ e ∈ atAddress nodes bytes, e.eval env = 0) ∧
        ∀ e ∈ c.operations.constraints, e.eval (.fromArray row.toArray (.empty SP1Field)) = 0) ∧
      PrivateSource.Valid port.1 ∧ PrivateSource.Contains port.1 port.2 :=
  and_congr_right fun _ => PrivateSource.lookupCircuit_spec _

private theorem decoded_query (env : Environment SP1Field) (nodes bytes : Nat) (last : Bool) :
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
theorem binds (nodesFit : nodes < 2^48) (cells : fields (width nodes bytes last) SP1Field)
    (ok : (circuit nodes bytes last).Spec cells) :
    let env := Environment.fromArray cells.toArray (.empty SP1Field)
    let q := valueFromOffset (PrivateSource.Input nodes bytes) 3 env
    let row := (valueFromOffset HintReadWordChip.RowInput (rowOffset nodes bytes) env).1
    (row.step last).word.Binds (Semantics.HintQueue.ofList (PrivateSource.hints q)).1 := by
  obtain ⟨_,valid,mem⟩ := (spec_iff cells).mp ok
  rw [decoded_query] at valid mem
  exact (PrivateSource.contains_binds valid ((PrivateSource.flags valid).1.trans_lt nodesFit) mem).2

private abbrev headerChip := HostHintReadChip.component (p := SP1Prime)

/-- Public address, shared private queue, final transfer and native syscall header. -/
def finalWidth (nodes bytes : Nat) := width nodes bytes true + headerChip.width

private def headerInput (nodes bytes : Nat) : Var HostHintReadChip.RowInput SP1Field :=
  varFromOffset HostHintReadChip.RowInput (width nodes bytes true)

private def headerQuery (nodes bytes : Nat) : Var (ProvablePair (PrivateSource.Input nodes bytes) Semantics.HintQueue.NodeRecord) SP1Field :=
  (varFromOffset (PrivateSource.Input nodes bytes) 3,(headerInput nodes bytes).1.node)

private theorem decoded_headerQuery (env : Environment SP1Field) :
    eval env (headerQuery nodes bytes) = (valueFromOffset (PrivateSource.Input nodes bytes) 3 env,
      (valueFromOffset HostHintReadChip.RowInput (width nodes bytes true) env).1.node) := by
  have decoded := eval_varFromOffset_valueFromOffset HostHintReadChip.RowInput (width nodes bytes true) env
  rw [CircuitType.eval_var_provablePair] at decoded
  have fields := congrArg Prod.fst decoded
  change eval env (headerInput nodes bytes).1 = _ at fields
  simp only [headerQuery, CircuitType.eval_var_provablePair, eval_varFromOffset_valueFromOffset]
  rw [← fields]
  simp only [circuit_norm]

/-- Authenticate a complete syscall header and its final RAM transfer. The native
cursor binds the clock, pointer, final address and index. The two lookup ports
use the same queue fields and both rows must be active. -/
def finalCall (nodes bytes : Nat) : FormalAssertion SP1Field (fields (finalWidth nodes bytes)) :=
  let W := finalWidth nodes bytes
  let h := headerInput nodes bytes
  let r := (nativeInput nodes bytes).1
  let header := SlotEnsemble.onFields W (RowConstraints.assertions headerChip.width headerChip.operations.constraints)
    (varFromOffset (fields headerChip.width) (width nodes bytes true))
  let active := RowConstraints.assertions W [h.2 - 1]
  let cursor := SlotEnsemble.onFields W (Gadgets.Equality.circuit HintReadWordChip.State) (h.1.final,r.next)
  let word := SlotEnsemble.onFields W (Gadgets.Equality.circuit Semantics.HintQueue.WordRecord) (h.1.endStep.word,(r.step true).word)
  let metadata := SlotEnsemble.onFields W (PrivateSource.nodeRows nodes bytes).lookup
    (headerQuery nodes bytes)
  (transfer nodes bytes W true).conjunction
    (header.conjunction (active.conjunction (cursor.conjunction (word.conjunction metadata))))

theorem finalCall_assumptions (cells : fields (finalWidth nodes bytes) SP1Field) : (finalCall nodes bytes).Assumptions cells :=
  ⟨⟨⟨trivial,trivial⟩,PrivateSource.lookupCircuit_assumptions _⟩,trivial,trivial,trivial,trivial,trivial⟩

private theorem node_binds {q : PrivateSource.Input nodes bytes SP1Field} {r : Semantics.HintQueue.NodeRecord SP1Field}
    (valid : PrivateSource.Valid q) (small : (PrivateSource.hints q).length < 2^48)
    (lookup : (PrivateSource.nodeRows nodes bytes).lookup.Spec (q,r)) :
    r.Binds (Semantics.HintQueue.ofList (PrivateSource.hints q)).1 := by
  have member := ((PrivateSource.nodeRows nodes bytes).lookup_spec (q,r)).mp lookup
  exact (Semantics.HintQueue.sourceTable_sound _ _
    ((PrivateSource.containsNode_iff valid small r).mp ((PrivateSource.nodeRows_contains q r).mp member))).2

/-- An accepting header authenticates the original node's unpadded length.
The paired transfer authenticates its padded RAM value in that same store. -/
theorem finalCall_binds (short : nodes < 2^48) (cells : fields (finalWidth nodes bytes) SP1Field)
    (ok : (finalCall nodes bytes).Spec cells) :
    let env := Environment.fromArray cells.toArray (.empty SP1Field)
    let q := valueFromOffset (PrivateSource.Input nodes bytes) 3 env
    let store := (Semantics.HintQueue.ofList (PrivateSource.hints q)).1
    let header := (valueFromOffset HostHintReadChip.RowInput (width nodes bytes true) env).1
    let row := (valueFromOffset HintReadWordChip.RowInput (rowOffset nodes bytes) env).1
    header.node.Binds store ∧ (row.step true).word.Binds store := by
  intro env q store header row
  have wordOK : (PrivateSource.lookupCircuit nodes bytes).Spec (eval env (query nodes bytes true)) := ok.1.2
  have nodeOK : (PrivateSource.nodeRows nodes bytes).lookup.Spec (eval env (headerQuery nodes bytes)) := ok.2.2.2.2.2
  rw [decoded_query] at wordOK
  rw [decoded_headerQuery] at nodeOK
  obtain ⟨valid,word⟩ := (PrivateSource.lookupCircuit_spec _).mp wordOK
  have small := (PrivateSource.flags valid).1.trans_lt short
  exact ⟨node_binds (q := q) (r := header.node) valid small nodeOK,
    (PrivateSource.contains_binds (r := (row.step true).word) valid small word).2⟩

end SP1Clean.Export.PrivateHintRead
