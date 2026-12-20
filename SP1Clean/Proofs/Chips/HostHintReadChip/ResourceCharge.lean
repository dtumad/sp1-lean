module

public import SP1Clean.Native.Operations.CumulativeTables
public import SP1Clean.Proofs.Chips.HostHintReadChip.Guarded
public import ToClean.Air.EnsembleRelabel
public import ToClean.Circuit.Receipt

/-! # An authenticated padded-write charge at the native HINT_READ handler

The handler publishes its already constrained span count in words, with the source's two
clock cells. An inactive header issues one zero-multiplicity receipt using its actual
cells. The shared addition table indexes all clock cells together with the resource key.
-/

public section

open Clean

namespace SP1Clean.CumulativeBudget.HintSource
open Circuit Air.Flat
variable {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)] (names : Names)

/-- Original HINT_READ handler columns from which the charge receipt is read. -/
abbrev Input := HostHintReadChip.RowInput

/-- Key one meters padded guest writes in units of eight bytes. -/
@[expose] def receipt {T : Type} [Zero T] [One T] (r : HostHintReadChip.Inputs T) : Charge T :=
  ((1,#v[r.call.clk_low,r.call.clk_high,0]),r.span.count)

/-- The guarded provider before publishing its work receipt. -/
abbrev old : GeneralFormalCircuit (ZMod p) Input unit := HostHintReadChip.guardedCircuit

/-- Publish the actual guarded row activity and its charge. -/
def projection : Receipt.Projection (ZMod p) Input Charge where
  gate r _ := r.2
  message r _ := receipt r.1

/-- Keep the original HINT_READ generation policy and assumptions without another table key. -/
@[expose] def component : Component (ZMod p) where
  circuit := Receipt.circuit old (chargeChannel names) (fun _ _ => trivial) projection
  generation := HostHintReadChip.component.generation
  Assumptions := (HostHintReadChip.component (p := p)).Assumptions
  circuit_assumptions_of_assumptions := (HostHintReadChip.component (p := p)).circuit_assumptions_of_assumptions

theorem channels : (component (p := p) names).circuit.channels =
    (HostHintReadChip.component (p := p)).circuit.channels ++ [(chargeChannel names).toRaw] := by
  change _ ++ (_ ++ _) = (_ ++ _) ++ _
  rw [List.append_assoc]
  rfl

/-- The source decorator preserves every physical operation affecting old validity. -/
theorem sameRows : Component.SameRows (fun ch => ch ≠ (chargeChannel names).toRaw)
    (component (p := p) names) HostHintReadChip.component where
  name := rfl
  width := rfl
  fixed := rfl
  constraints := Receipt.constraints _ _ (fun _ _ => trivial) projection
  lookups := Receipt.lookups _ _ (fun _ _ => trivial) projection
  interactions := Receipt.interactions _ _ (fun _ _ => trivial) projection

omit [Fact (2^25 < p)] in
private theorem gate_eval (env : Environment (ZMod p)) (r : Var Input (ZMod p)) (n : ℕ) :
    eval env (projection.gate r n) = (eval env r).2 := by simp only [projection,Input,circuit_norm]

omit [Fact (2^25 < p)] in
private theorem msg_eval (env : Environment (ZMod p)) (r : Var Input (ZMod p)) (n : ℕ) :
    eval env (projection.message r n) = receipt (eval env r).1 := by
  rcases r with ⟨⟨call, previous, node, span, lastIndex, lastValue⟩, active⟩
  rcases call with ⟨high, low, code, arg1, arg2, result⟩
  rcases span with ⟨start, quotients, length, last, count⟩
  simp only [projection,receipt,Input,HostHintReadChip.RowInput,circuit_norm]

omit [Fact (2^25 < p)] in
private theorem finish (env : Environment (ZMod p)) (r : Var Input (ZMod p)) (n : ℕ) (v : Input (ZMod p))
    (known : eval env r = v) :
    [(chargeChannel names).pushedIfValue (eval env (projection.gate r n)) (eval env (projection.message r n))] =
      [(chargeChannel names).pushedIfValue v.2 (receipt v.1)] := by
  rw [gate_eval,msg_eval,known]

attribute [local irreducible] varFromOffset valueFromOffset receipt

/-- The added receipt uses the exact cells of its original physical HINT_READ environment. -/
theorem issued (env : Environment (ZMod p)) (fresh : (chargeChannel names).toRaw ∉ (HostHintReadChip.component (p := p)).circuit.channels) :
    let r := valueFromOffset Input 0 env
    (component names).operations.interactionValuesWith (chargeChannel names).toRaw env =
      [(chargeChannel names).pushedIfValue r.2 (receipt r.1)] := by
  have raw := Receipt.row_receipt (Input := Input) old (chargeChannel names) (fun _ _ => trivial) projection fresh env
  apply raw.trans
  exact finish names env (varFromOffset Input 0) (size Input) (valueFromOffset Input 0 env)
    (eval_varFromOffset_valueFromOffset Input 0 env)

end SP1Clean.CumulativeBudget.HintSource
