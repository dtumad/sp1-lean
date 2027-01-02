module

public import SP1Clean.Proofs.Operations.HintOccupancyRows
import ToClean.Air.ChannelClosure
public import ToClean.Air.GuardedLedger

/-! # Evaluated ledgers of the guarded suffix table

A padded row has a physical ticket pull, parent pull and child publication. Their
multiplicities come from the same activity bit and the actual child reader column.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy

open Circuit Air.Flat Semantics
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (limits : ResourceLimits)

/-- The complete row ledger in physical order. -/
@[expose] def Step.values (r : Step (ZMod p) × ZMod p) : List (Interaction (ZMod p)) :=
  [nodeTicket.pulledIfValue r.2 r.1.node,channel.pulledIfValue r.2 r.1.parent,channel.pushedIfValue (r.2*r.1.readers) r.1.child]

private theorem guarded_values (x : Var (ProvablePair Step field) (ZMod p)) (m : ℕ) (env : Environment (ZMod p)) :
    ((Guarded.main (stepCircuit limits) (stepSupported limits) x).operations m).interactionValues env = Step.values (eval env x) := by
  rw [Operations.interactionValues,Guarded.main_interactions]
  change (((((stepMain limits x.1).operations m).interactions.map _).map _) = _)
  rw [step_ledger]
  simp only [List.map_cons,List.map_nil,AbstractInteraction.eval_guard]
  simp only [Channel.eval_pulled,Channel.eval_emitted]
  rcases x with ⟨⟨⟨_,_,_⟩,⟨_,_⟩,⟨_,_⟩,_⟩,_⟩
  simp only [Step.values,Step.parent,Step.child,Channel.pulledIfValue,Channel.pulledValue,Channel.pushedIfValue,mul_one,circuit_norm]

/-- The row is read directly from the physical component's environment. -/
theorem physical_values (env : Environment (ZMod p)) :
    (stepComponent limits).operations.interactionValues env =
      Step.values (valueFromOffset (ProvablePair Step field) 0 env) := by
  rw [Operations.interactionValues,Component.interactions_eq]
  exact (guarded_values limits _ _ env).trans (congrArg Step.values (eval_varFromOffset_valueFromOffset _ 0 env))

end SP1Clean.HintNodeOccupancy
