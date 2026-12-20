module

public import SP1Clean.Native.Operations.CumulativeTables
public import SP1Clean.Proofs.Operations.WriteDispatch
public import ToClean.Air.EnsembleRelabel
public import ToClean.Circuit.Receipt

/-! # Issuing an authenticated cumulative charge at the original WRITE dispatch slot

The retained guarded row issues its existing three-limb payload length at its own ECALL
clock. The historical and decorated circuits have identical columns, assertions and
lookups, and the added occurrence retains the original activity even on padding.
-/

public section

open Clean

namespace SP1Clean.CumulativeBudget.ReadSource
open Circuit Air.Flat WriteEffects
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (names : Names)
/-- Original WRITE dispatch columns paired with their activity bit. -/
abbrev Input := ProvablePair Dispatch field

/-- Resource key zero owns the recorded WRITE length. -/
@[expose] def receipt {T : Type} [Zero T] (r : Dispatch T) : Charge T := ((0,r.request.header.clock),r.payloadLength)

/-- The guarded provider before publishing its work receipt. -/
abbrev old : GeneralFormalCircuit (ZMod p) Input unit := Guarded.circuit dispatchCircuit inferInstance

/-- Publish the actual guarded row activity and its charge. -/
def projection : Receipt.Projection (ZMod p) Input Charge where
  gate r _ := r.2
  message r _ := receipt r.1

/-- Keep the original dispatch generation policy and assumptions without another table key. -/
@[expose] def component : Component (ZMod p) where
  circuit := Receipt.circuit old (chargeChannel names) (fun _ _ => trivial) projection
  generation := dispatchComponent.generation
  Assumptions := (dispatchComponent (p := p)).Assumptions
  circuit_assumptions_of_assumptions := (dispatchComponent (p := p)).circuit_assumptions_of_assumptions

theorem channels : (component (p := p) names).circuit.channels =
    (dispatchComponent (p := p)).circuit.channels ++ [(chargeChannel names).toRaw] := by
  change _ ++ (_ ++ _) = (_ ++ _) ++ _
  rw [List.append_assoc]
  rfl

/-- The source decorator preserves every physical operation affecting old validity. -/
theorem sameRows : Component.SameRows (fun ch => ch ≠ (chargeChannel names).toRaw)
    (component (p := p) names) dispatchComponent where
  name := rfl
  width := rfl
  fixed := rfl
  constraints := Receipt.constraints _ _ (fun _ _ => trivial) projection
  lookups := Receipt.lookups _ _ (fun _ _ => trivial) projection
  interactions := Receipt.interactions _ _ (fun _ _ => trivial) projection

omit [Fact (2^17 < p)] in
private theorem gate_eval (env : Environment (ZMod p)) (r : Var Input (ZMod p)) (n : ℕ) :
    eval env (projection.gate r n) = (eval env r).2 := by simp only [projection,Input,circuit_norm]

omit [Fact (2^17 < p)] in
private theorem msg_eval (env : Environment (ZMod p)) (r : Var Input (ZMod p)) (n : ℕ) :
    eval env (projection.message r n) = receipt (eval env r).1 := by simp only [projection,receipt,Input,circuit_norm]

omit [Fact (2^17 < p)] in
private theorem finish (env : Environment (ZMod p)) (r : Var Input (ZMod p)) (n : ℕ) (v : Input (ZMod p))
    (known : eval env r = v) :
    [(chargeChannel names).pushedIfValue (eval env (projection.gate r n)) (eval env (projection.message r n))] =
      [(chargeChannel names).pushedIfValue v.2 (receipt v.1)] := by
  rw [gate_eval,msg_eval,known]

attribute [local irreducible] varFromOffset valueFromOffset receipt

/-- The added receipt uses the exact cells of its genuine physical dispatch environment. -/
theorem issued (env : Environment (ZMod p)) (fresh : (chargeChannel names).toRaw ∉ (dispatchComponent (p := p)).circuit.channels) :
    let r := valueFromOffset Input 0 env
    (component names).operations.interactionValuesWith (chargeChannel names).toRaw env =
      [(chargeChannel names).pushedIfValue r.2 (receipt r.1)] := by
  have raw := Receipt.row_receipt (Input := Input) old (chargeChannel names) (fun _ _ => trivial) projection fresh env
  apply raw.trans
  exact finish names env (varFromOffset Input 0) (size Input) (valueFromOffset Input 0 env)
    (eval_varFromOffset_valueFromOffset Input 0 env)

end SP1Clean.CumulativeBudget.ReadSource
