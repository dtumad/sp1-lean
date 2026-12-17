module

public import SP1Clean.Proofs.Chips.HostCommitChip.Ledger
import Mathlib.Tactic.IntervalCases

/-! # Historical PublicValues supplied by each original commitment bank row -/

public section

open Clean

namespace SP1Clean.HostCommitChip
open Circuit Channels
variable {p : ℕ} [Fact p.Prime]

/-- The historical flag and digest payloads at the original physical bank slot. -/
@[expose] def publicMessages (deferred : Bool) (slot : Fin 8) (input : Inputs (ZMod p)) : List (PublicValueMsg (ZMod p)) :=
  if deferred then
    [PublicValueMsg.scalar 147 1,PublicValueMsg.atSlot 72 1 slot (input.call.arg2[0] + input.call.arg2[1] * 65536)]
  else PublicValueMsg.scalar 145 1 :: List.ofFn (fun i : Fin 4 =>
    PublicValueMsg.atSlot (32 + i.val : ℕ) 4 slot (input.digest (256 : ZMod p)⁻¹)[i.val])

private theorem scalar_eval (env : Environment (ZMod p)) (a b : Expression (ZMod p)) :
    Eval.eval env (PublicValueMsg.scalar a b) = PublicValueMsg.scalar (env a) (env b) := by
  simp only [PublicValueMsg.scalar,circuit_norm]

private theorem slot_eval (env : Environment (ZMod p)) (a b v : Expression (ZMod p)) (s : Fin 8) :
    Eval.eval env (PublicValueMsg.atSlot a b s v) = PublicValueMsg.atSlot (env a) (env b) s (env v) := by
  simp only [PublicValueMsg.atSlot,circuit_norm]
  congr 1
  funext i
  split <;> simp [circuit_norm]

private theorem eval_digest (env : Environment (ZMod p)) (r : Var Inputs (ZMod p)) (i : ℕ) (hi : i < 4) :
    env ((r.digest (Expression.const (256 : ZMod p)⁻¹))[i]) =
      ((Eval.eval env r).digest (256 : ZMod p)⁻¹)[i] := by
  obtain ⟨⟨_,_,_,_,arg2,_,_⟩,_,_,⟨low⟩⟩ := r
  interval_cases i <;> simp [Inputs.digest,circuit_norm]

variable [Fact (2^25 < p)]

private theorem active_public (deferred : Bool) (slot : Fin 8) (r : Var Inputs (ZMod p)) (env : Environment (ZMod p)) (offset : ℕ) :
    ((main deferred slot r).operations offset).interactionValuesWith publicValuesChannel.toRaw env =
      (publicMessages deferred slot (Eval.eval env r)).map publicValuesChannel.pushedValue := by
  rw [Operations.interactionValuesWith,main_public_interactions]
  cases deferred <;> simp only [publicInteractions,publicMessages,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
    List.map_nil,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil]
  all_goals
    repeat rw [Channel.eval_pushed (channel := publicValuesChannel)]
    simp only [scalar_eval,slot_eval]
    simp only [eval_digest,circuit_norm]

/-- The row guard preserves all five primary or two deferred occurrences and scales
every publication by the actual bank row activity. -/
theorem guarded_public (deferred : Bool) (slot : Fin 8) (input : Var RowInput (ZMod p))
    (offset : ℕ) (env : Environment (ZMod p)) :
    (((circuit deferred slot).main input).operations offset).interactionValuesWith publicValuesChannel.toRaw env =
      (publicMessages deferred slot (Eval.eval env input.1)).map (publicValuesChannel.pushedIfValue (env input.2)) := by
  change ((Guarded.main (activeCircuit deferred slot) (guardSupported deferred slot) input).operations offset).interactionValuesWith _ env = _
  rw [Guarded.main_interactionValuesWith]
  simp only [activeCircuit,active_public,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro msg _
  simp only [Channel.pushedValue,Channel.pushedIfValue,mul_one]

end SP1Clean.HostCommitChip
