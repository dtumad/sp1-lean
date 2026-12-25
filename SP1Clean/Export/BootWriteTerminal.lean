module

public import SP1Clean.Export.BootWriteCursor
import ToClean.Circuit.SubcircuitProjection

/-! # The WRITE terminal with a variable outgoing cursor

The closing row reads the last WRITE clock and the gap to the endpoint.
It uses the ordinary address adder at its original auxiliary offset. The
row and the verifier share a single expression for the outgoing cursor.
Specializing it recovers the literal native assertion and interaction lists.
-/

public section

open Clean

namespace SP1Clean.Export.BootWriteTerminal
open Air.Flat Circuit Semantics FormalModel BootExecution WriteEffects

/-- The first three wires of the cursor are exactly its clock. -/
private theorem clock_cells {R : Type} (s : StreamCursor R) :
    (toElements s).toList.take 3 = s.clock.toList := by
  rw [ProvableStruct.toList_toElements]
  rcases s with ⟨t, a, b, c, d⟩
  change (t.toList ++ (a.toList ++ (b.toList ++ (c.toList ++ (d.toList ++ []))))).take 3 = t.toList
  exact List.take_left' (by simp)

-- The native adder lifts just the clock, while both channels lift the whole cursor.
private theorem const_clock (s : StreamCursor SP1Field) :
    (const s).clock = const (M := fields 3) s.clock := by
  have flat : toElements (const s) = (toElements s).map Expression.const := by
    rw [Clean.const, ProvableType.toElements_fromElements]
  apply Vector.toList_inj.mp
  rw [← clock_cells, flat, Vector.toList_map, ← List.map_take, clock_cells,
    ProvableType.Clean.const_fields, Vector.toList_map]

/-- The two ticket checks precede the unchanged adder. Its witnesses begin at
`offset`, so a caller can place them directly in the original physical suffix. -/
@[expose] def constraintsAt (stop : Var StreamCursor SP1Field) (r : Var CloseInput SP1Field) (offset : Nat) :
    List (Expression SP1Field) :=
  (r.ticket - 1) :: (r.count - r.ticket) ::
    ((AddressSum.circuit.main ⟨r.prior, r.gap, stop.clock⟩).operations offset).constraints

/-- The row consumes the preceding cursor and publishes the counted ticket. -/
@[expose] def interactionsAt (stop : Var StreamCursor SP1Field) (r : Var CloseInput SP1Field) :
    List (AbstractInteraction SP1Field) :=
  [(cursorChannel.pulled (r.source stop)).toRaw, (closeChannel.pushedIf r.count stop).toRaw]

/-- Arithmetic in the native component's row coordinates. -/
@[expose] def constraints (stop : Var StreamCursor SP1Field) : List (Expression SP1Field) :=
  constraintsAt stop (varFromOffset CloseInput 0) (size CloseInput)

/-- Both occurrences in the native component's row coordinates. -/
@[expose] def interactions (stop : Var StreamCursor SP1Field) : List (AbstractInteraction SP1Field) :=
  interactionsAt stop (varFromOffset CloseInput 0)

/-- The verifier seeds the cursor and consumes the same terminal ticket. -/
@[expose] def verifier (start : StreamCursor SP1Field) (stop : Var StreamCursor SP1Field) :
    List (AbstractInteraction SP1Field) :=
  [(cursorChannel.pushed (const start)).toRaw, (closeChannel.pulled stop).toRaw]

/-- The prior clock comes from the row even when the counters are computed
from advice. The ticket still uses the row's actual multiplicity. -/
theorem eval_interactionsAt (env : Environment SP1Field) (stop : Var StreamCursor SP1Field) (r : Var CloseInput SP1Field) :
    (interactionsAt stop r).map (AbstractInteraction.eval env) =
      [cursorChannel.pulledValue ((eval env r).source (eval env stop)),
       closeChannel.pushedIfValue (eval env r.count) (eval env stop)] := by
  have prior : eval env (r.source stop) = (eval env r).source (eval env stop) := by
    rcases r with ⟨_, _, _, _⟩
    rcases stop with ⟨_, _, _, _, _⟩
    simp only [CloseInput.source, circuit_norm]
  simp only [interactionsAt, List.map_cons, List.map_nil, Channel.eval_pulled,
    Channel.eval_pushedIf, prior]

theorem eval_verifier (env : Environment SP1Field) (start : StreamCursor SP1Field) (stop : Var StreamCursor SP1Field) :
    (verifier start stop).map (AbstractInteraction.eval env) =
      [cursorChannel.pushedValue start, closeChannel.pulledValue (eval env stop)] := by
  simp only [verifier, List.map_cons, List.map_nil, Channel.eval_pushed,
    Channel.eval_pulled, ProvableType.Clean.eval_const]

private theorem main_constraints (stop : StreamCursor SP1Field) (r : Var CloseInput SP1Field) (offset : Nat) :
    ((closeMain stop r).operations offset).constraints = constraintsAt (const stop) r offset := by
  rw [constraintsAt, const_clock]
  simp only [closeMain, circuit_norm]

private theorem main_interactions (stop : StreamCursor SP1Field) (r : Var CloseInput SP1Field) (offset : Nat) :
    ((closeMain stop r).operations offset).interactions = interactionsAt (const stop) r := by
  have silent (x : Var AddressSum.Inputs SP1Field) (n : Nat) :
      FlatOperation.interactions (AddressSum.circuit.toSubcircuit n x).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact AddressSum.interactions x n
  simp only [closeMain, interactionsAt, circuit_norm, silent]

variable (source target : ExecutionSnapshot)

/-- Specialization preserves every native equation, including all carry and bit columns. -/
theorem constraints_eq :
    (closeComponent (p := SP1Prime) source target).operations.constraints =
      constraints (const (finalCursor target.clock (.fromEndpoints source.host target.host))) := by
  rw [Component.constraints_eq]
  exact main_constraints (finalCursor target.clock (.fromEndpoints source.host target.host))
    (varFromOffset CloseInput 0) (size CloseInput)

/-- Specialization retains the order and the multiplicities of the two physical ports. -/
theorem interactions_eq :
    (closeComponent (p := SP1Prime) source target).operations.interactions =
      interactions (const (finalCursor target.clock (.fromEndpoints source.host target.host))) := by
  rw [Component.interactions_eq]
  exact main_interactions (finalCursor target.clock (.fromEndpoints source.host target.host))
    (varFromOffset CloseInput 0) (size CloseInput)

/-- This closed verifier contributes just the two displayed occurrences. -/
theorem verifier_eq :
    (cursorEndpoint (p := SP1Prime) source target).operations.interactions =
      verifier (initialCursor source.clock)
        (const (finalCursor target.clock (.fromEndpoints source.host target.host))) :=
  rfl

theorem verifier_constraints :
    (cursorEndpoint (p := SP1Prime) source target).operations.constraints = [] :=
  rfl

/-- All three projections use the same packed header and advice masks. The
initial clock is one regardless of the submitted boot hint suffix. -/
theorem packed_eq {c : BootClaim} {layout : Layout} (w : EditWitness c layout)
    (valid : Advice.Valid w.advice)
    (header : SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field)) =
      bootHeader c w.cells.toArray) :
    let stop := BootWriteCursor.cursor c w.advice (BootWriteCursor.parts (SlotEnsemble.header SP1PublicIO
      (Environment.fromArray w.cells.toArray (.empty SP1Field)))).address
    let s := c.boot w.hints
    let t := w.packed.target
    (closeComponent (p := SP1Prime) s t).operations.constraints = constraints (const stop) ∧
    (closeComponent (p := SP1Prime) s t).operations.interactions = interactions (const stop) ∧
    (cursorEndpoint (p := SP1Prime) s t).operations.interactions = verifier (initialCursor 1) (const stop) := by
  intro stop s t
  have same : stop = finalCursor t.clock (.fromEndpoints s.host t.host) :=
    BootWriteCursor.packed_eq w valid header
  rw [same]
  exact ⟨constraints_eq s t, interactions_eq s t, verifier_eq s t⟩

end SP1Clean.Export.BootWriteTerminal
