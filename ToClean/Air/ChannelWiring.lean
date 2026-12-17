module

public import ToClean.Air.RowConstraints

/-! # Channel balance derived from physical cells

Clean's flat operations describe every channel message and multiplicity with expressions
over a physical row. Rebinding those expressions to a common circuit input lets an arithmetic
backend check channel balance using the same cells as the component assertions. Channel
selection and message widths depend only on the installed operations.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.ChannelWiring
open Circuit RowConstraints

variable {F : Type} [FiniteField F]

/-- Rebind one complete occurrence to the cells of its source row. -/
def onCells {width : Nat} (cells : Var (fields width) F) (i : AbstractInteraction F) :
    AbstractInteraction F :=
  { i with mult := onRow cells i.mult, msg := i.msg.map (onRow cells) }

/-- Rebinding preserves the original evaluated occurrence, including its channel and direction. -/
theorem eval_onCells {width : Nat} (cells : Var (fields width) F) (env : Environment F)
    (data : ProverData F) (i : AbstractInteraction F) :
    (onCells cells i).eval env = i.eval (.fromArray (eval env cells).toArray data) := by
  have agrees (e : Expression F) :
      (onRow cells e).eval env = e.eval (.fromArray (eval env cells).toArray data) :=
    (eval_onRow cells env e).trans
      (Expression.eval_congr (env := .fromArray (eval env cells).toArray (.empty F))
        (env' := .fromArray (eval env cells).toArray data) rfl e)
  simp only [AbstractInteraction.eval, onCells, Vector.map_map, Function.comp_def, agrees]

/-- All occurrences in the source operation list, in their original order. -/
def row {width : Nat} (ops : Operations F) (cells : Var (fields width) F) : List (AbstractInteraction F) :=
  ops.interactions.map (onCells cells)

theorem eval_row {width : Nat} (ops : Operations F) (cells : Var (fields width) F) (env : Environment F)
    (data : ProverData F) :
    (row ops cells).map (AbstractInteraction.eval env) =
      ops.interactionValues (.fromArray (eval env cells).toArray data) := by
  simp only [row, Operations.interactionValues, List.map_map, Function.comp_def, eval_onCells _ _ data]

/-- Keep the source multiplicity and apply its push or pull sign. -/
def signed (i : AbstractInteraction F) : Expression F :=
  match i.direction with
  | .push => i.mult
  | .pull => -i.mult

private theorem eval_signed (env : Environment F) (i : AbstractInteraction F) :
    (signed i).eval env = (i.eval env).signedMult := by
  cases i with
  | mk _ dir _ _ => cases dir <;> simp [signed, AbstractInteraction.eval, Interaction.signedMult, circuit_norm]

/-- Evaluate the original source expressions as the inputs to the balance assertion.
There are no independent message or weight cells. -/
def inputWires {width arity : Nat} (xs : List (AbstractInteraction F))
    (shape : ∀ i ∈ xs, i.channel.arity = arity) (cells : Var (fields width) F) :
    Var (LogUpCircuit.Input arity xs.length) F :=
  let rows := xs.toArray
  (Vector.ofFn (fun j => ((rows[j.val].msg.map (onRow cells)).cast (shape _ (by simp [rows])))),
    Vector.ofFn fun j => onRow cells (signed rows[j.val]))

/-- Read the complete messages and signed weights from a fixed array of source cells. -/
def inputValues {width arity : Nat} (xs : List (AbstractInteraction F))
    (shape : ∀ i ∈ xs, i.channel.arity = arity) (cells : Vector F width) :
    LogUpCircuit.Input arity xs.length F :=
  let rows := xs.toArray
  let env := Environment.fromArray cells.toArray (.empty F)
  (Vector.ofFn (fun j => (rows[j.val].msg.map (Expression.eval env)).cast (shape _ (by simp [rows]))),
    Vector.ofFn fun j => (rows[j.val].eval env).signedMult)

/-- Evaluating the wiring recovers exactly the ledger at the given physical cells. -/
theorem eval_input {width arity : Nat} (xs : List (AbstractInteraction F))
    (shape : ∀ i ∈ xs, i.channel.arity = arity) (cells : Var (fields width) F) (env : Environment F) :
    eval env (inputWires xs shape cells) = inputValues xs shape (eval env cells) := by
  apply Prod.ext
  · ext k hk i hi
    simp [inputWires, inputValues, circuit_norm, eval_onRow]
    exact ProvableType.Clean.getElem_eval_fields ..
  · ext k hk
    simp [inputWires, inputValues, circuit_norm, eval_onRow, eval_signed]

/-- The fixed-width ledger at the source cells has exactly their native signed balance. -/
theorem balanced_inputValues {width arity : Nat} (xs : List (AbstractInteraction F))
    (shape : ∀ i ∈ xs, i.channel.arity = arity) (cells : Vector F width) :
    LogUpCircuit.Balanced (inputValues xs shape cells) ↔
      LogUpBalanced (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))) := by
  let rowEnv := Environment.fromArray cells.toArray (.empty F)
  let events (j : Fin xs.length) := xs[j.val].eval rowEnv
  have rows : List.ofFn events = xs.map (AbstractInteraction.eval rowEnv) := by simp [events]
  rw [← rows]
  apply LogUpCircuit.balanced_iff_logUp
  · intro j
    simp [inputValues, events, rowEnv, AbstractInteraction.eval]
  · intro j
    simp [inputValues, events, rowEnv]

/-- An arithmetic assertion over the source cells for a channel's fixed list of occurrences. -/
def circuit (width arity : Nat) (xs : List (AbstractInteraction F))
    (shape : ∀ i ∈ xs, i.channel.arity = arity) : FormalAssertion F (fields width) where
  main cells := assertion (LogUpCircuit.circuit arity xs.length) (inputWires xs shape cells)
  computableWitnesses := by
    simp only [circuit_norm]
    intro n cells env env'
    constructor
    · intro same
      apply FormalAssertion.toSubcircuit_computableWitnesses _ rfl
      intro _
      rw [eval_input, eval_input, same]
    · exact fun _ _ => rfl
  Spec cells := LogUpBalanced (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F))))
  soundness := by
    circuit_proof_start [LogUpCircuit.circuit]
    subst input
    apply (balanced_inputValues xs shape _).mp
    rw [← eval_input xs shape input_var env]
    simpa only [circuit_norm] using h_holds
  completeness := by
    circuit_proof_start [LogUpCircuit.circuit]
    subst input
    have balanced := (balanced_inputValues xs shape _).mpr h_spec
    rw [← eval_input xs shape input_var env.toEnvironment] at balanced
    simpa only [circuit_norm] using balanced

/-- Select a channel by registry name and reject a same-name occurrence of the wrong width. -/
def forChannel? (width : Nat) (ch : RawChannel F) (ledger : List (AbstractInteraction F)) :
    Option (FormalAssertion F (fields width)) :=
  let xs := ledger.filter fun i => i.channel.name == ch.name
  if shape : ∀ i ∈ xs, i.channel.arity = ch.arity then some (circuit width ch.arity xs shape) else none

/-- A successfully compiled channel proves exact balance of the source occurrences.
Selection depends only on the installed channel names and widths. -/
theorem forChannel?_iff {width : Nat} (ch : RawChannel F)
    (ledger : List (AbstractInteraction F)) (cells : Vector F width) :
    (∃ c, forChannel? width ch ledger = some c ∧ c.Spec cells) ↔
      (∀ i ∈ ledger.filter (fun i => i.channel.name == ch.name), i.channel.arity = ch.arity) ∧
      LogUpBalanced ((ledger.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))).filter
        fun i => i.channel.name == ch.name) := by
  simp only [List.filter_map, Function.comp_def, AbstractInteraction.eval_channel]
  unfold forChannel?
  dsimp only
  split
  next shape =>
    rw [and_iff_right shape]
    simp only [Option.some.injEq, exists_eq_left']
    rfl
  next malformed =>
    rw [iff_false_intro malformed, false_and]
    simp

end Clean.Air.Flat.ChannelWiring
