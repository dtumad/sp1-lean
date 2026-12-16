module

public import ToClean.Air.Realizes
public import ToClean.Air.EnsembleCheck
public import ToClean.Air.UnitBalance
public import ToClean.Air.TableBuild
public import ToClean.Circuit.VerifierInteractions
public import SP1ToMathlib.RankedGrounding
public import Clean.Utils.Tactics.CircuitProofStart
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Nodup

/-! # A two-address memory with private reads and writes

Clean's flat ensemble API lets a verifier authenticate an unordered table of accesses.
Here the State channel carries the clock and both memory cells. Its exact balance and
the bounded clock recover a PolyFun trace including the value of every read. The private
accesses may be in any physical order. The construction uses no static lookups, so it
also admits a single fixed-capacity verifier with vacant slots.
-/

@[expose] public section

namespace Air.Flat.MemoryExample

open Circuit PFunctor PFunctor.DynSystem

/-- The four-access budget costs ten State occurrences in this field. -/
abbrev F := ZMod 17

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Address false selects the first cell. A read records its observed value. -/
structure Access where
  /-- Select the first cell with false and the second with true. -/
  address : Bool
  /-- True updates the selected cell, false reads it. -/
  write : Bool
  /-- The new value on a write or the observed value on a read. -/
  value : F
deriving DecidableEq, Repr

/-- A write accepts any value. A read must report the current value. -/
def Access.enabled (a : Access) (m : fieldPair F) : Bool :=
  a.write || a.value == (if a.address then m.2 else m.1)

/-- Only a write changes the addressed cell. -/
def Access.next (a : Access) (m : fieldPair F) : fieldPair F :=
  if a.write then (if a.address then (m.1, a.value) else (a.value, m.2)) else m

/-- A memory may be asked to perform any enabled access. -/
def interface : PFunctor where
  A := fieldPair F
  B m := { a : Access // a.enabled m = true }

/-- The semantic state consists of just the two cells. -/
@[reducible] def machine : Labeled interface where
  State := fieldPair F
  toDynSystem := DynSystem.mk' id (fun m a => a.val.next m)
  Event := Access
  event _ a := a.val

/-- Initial memory, followed by the access count and final memory. -/
abbrev Header := ProvablePair fieldPair fieldTriple

/-- Forget the public length when reading the semantic endpoints. -/
def boundary (input : Header F) : machine.State × machine.State := (input.1, input.2.2)

/-- The public count is exact and at most four. -/
def admissible (input : Header F) (events : List Access) : Prop :=
  input.2.1.val = events.length ∧ events.length ≤ 4

/-- Replay private accesses, failing on the first stale read. -/
def replay (m : fieldPair F) : List Access → Option (fieldPair F)
  | [] => some m
  | a :: rest => if a.enabled m then replay (a.next m) rest else none

/-- Replay checks precisely the trace of the semantic machine. -/
theorem replay_iff (start finish : fieldPair F) (events : List Access) :
    replay start events = some finish ↔ machine.Trace start events finish := by
  constructor
  · induction events generalizing start with
    | nil =>
      intro ok
      obtain rfl := Option.some.inj ok
      exact Labeled.Trace.nil _
    | cons a rest ih =>
      rw [replay]
      split
      next enabled =>
        intro ok
        obtain ⟨n, path, rfl, rfl⟩ := ih _ ok
        exact ⟨n + 1, .step ⟨a, enabled⟩ path, rfl, rfl⟩
      next => simp
  · rintro ⟨n, path, rfl, rfl⟩
    induction path with
    | nil => rfl
    | @step m n a rest ih =>
      change replay m (a.val :: rest.events machine.event) = some rest.last
      have ok : a.val.enabled m = true := a.property
      rw [replay, ite_eq_left ok]
      exact ih

/-- Input fields of one physical row, grouped as state and request. -/
abbrev Row := ProvablePair fieldTriple fieldTriple

/-- Canonical private encoding in address, write, value order. -/
def Access.code (a : Access) : fieldTriple F :=
  (if a.address then 1 else 0, if a.write then 1 else 0, a.value)

/-- Read the operation asserted by a row. Canonical encoding is checked separately. -/
def access (code : fieldTriple F) : Access :=
  ⟨decide (code.1 = 1), decide (code.2.1 = 1), code.2.2⟩

/-- Encoding preserves the selected address, direction and data. -/
@[simp] theorem access_code (a : Access) : access a.code = a := by
  rcases a with ⟨_ | _, _ | _, v⟩ <;> simp [access, Access.code]

/-- Semantic contract of one physical row. -/
def ValidRow (row : Row F) : Prop :=
  row.1.1.val < 4 ∧ (access row.2).code = row.2 ∧ (access row.2).enabled row.1.2 = true

private theorem clock_iff (t : F) :
    t * (t - 1) * (t - 2) * (t - 3) = 0 ↔ t.val < 4 := by
  simp only [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (((rfl | rfl) | rfl) | rfl) <;> decide
  · intro small
    have values : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by omega
    rw [← ZMod.natCast_zmod_val t]
    rcases values with h | h | h | h <;> rw [h] <;> decide

private theorem row_iff (t x y a w v : F) :
    (t * (t - 1) * (t - 2) * (t - 3) = 0 ∧ a * (a - 1) = 0 ∧ w * (w - 1) = 0 ∧
      (1 - w) * (v - ((1 - a) * x + a * y)) = 0) ↔ ValidRow ((t, x, y), a, w, v) := by
  rw [clock_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨addr, write, read⟩
    rw [mul_eq_zero, sub_eq_zero] at addr write
    rcases addr with rfl | rfl <;> rcases write with rfl | rfl <;>
      simp_all [access, Access.code, Access.enabled, sub_eq_zero]
  · rintro ⟨same, enabled⟩
    generalize access (a, w, v) = e at same enabled
    rcases e with ⟨_ | _, _ | _, data⟩ <;>
      simp [Access.code, Access.enabled] at same enabled <;>
      obtain ⟨rfl, rfl, rfl⟩ := same <;> simp_all

/-- A read may set the selected cell to the request value because it has just
proved that this value equals the existing contents. -/
def update {K : Type} [One K] [Sub K] [Mul K] [Add K] (m : K × K) (a v : K) : K × K :=
  ((1 - a) * v + a * m.1, (1 - a) * m.2 + a * v)

private theorem update_code {e : Access} {m : fieldPair F} (ok : e.enabled m) :
    update m e.code.1 e.code.2.2 = e.next m := by
  rcases e with ⟨_ | _, _ | _, v⟩ <;>
    simp_all [update, Access.code, Access.next, Access.enabled]

/-- A State message carries the clock followed by both cells. -/
def state : Channel F fieldTriple where
  name := "MemoryState"
  Guarantees _ _ := True

/-- The local gates check the clock, address, operation and reported read. -/
def transitionMain (row : Var Row F) : Circuit F Unit := do
  let (t, x, y) := row.1
  let (a, w, v) := row.2
  assertZero (t * (t - 1) * (t - 2) * (t - 3))
  assertZero (a * (a - 1))
  assertZero (w * (w - 1))
  assertZero ((1 - w) * (v - ((1 - a) * x + a * y)))
  state.pull (t, x, y)
  state.push (t + 1, update (x, y) a v)

/-- Check a single enabled access. The channel supplies global chronology. -/
def transition : GeneralFormalCircuit F Row unit where
  name := "MemoryAccess"
  main := transitionMain
  Spec row _ _ := ValidRow row
  ProverAssumptions row _ _ := ValidRow row
  soundness := by
    circuit_proof_start [transitionMain, state, update]
    simp_all only [Prod.ext_iff, and_assoc]
    exact (row_iff ..).mp h_holds
  completeness := by
    circuit_proof_start [transitionMain, state, update]
    simp_all only [Prod.ext_iff, and_assoc]
    exact (row_iff ..).mpr h_assumptions

/-- Witness generation may read the private access indexed by the State clock.
The direct compiler below emits exactly the necessary rows without scheduler padding. -/
def component : Component F where
  circuit := transition
  generation := .demand {
    channel := state
    trigger := .push
    guard previous := .lt previous.1.val 4
    input previous := pure
      ((previous.1, previous.2.1, previous.2.2),
        .witness (.hintGet "access" 3 previous.1.val 0),
        .witness (.hintGet "access" 3 previous.1.val 1),
        .witness (.hintGet "access" 3 previous.1.val 2))
  }
  Assumptions := transition.Assumptions

/-- The verifier starts the clock at zero and closes it at the public length. -/
def verifier : Verifier.Program F Header where
  main input := do
    Verifier.push state (0, input.1)
    Verifier.pull state input.2
  Spec _ _ := True
  soundness := by intros; trivial

/-- One access table and a single typed channel. -/
def ensemble : Ensemble F Header where
  tables := [component]
  unique_names := List.nodup_singleton _
  channels := [state.toRaw]
  unique_channel_names := List.nodup_singleton _
  tables_channels := by
    intro table member
    obtain rfl := List.mem_singleton.mp member
    change [state.toRaw] ++ [] ⊆ _
    simp
  verifier := verifier
  verifier_channels := by
    intro channel member
    rw [Verifier.Program.mem_channels_iff, Operations.channels] at member
    simpa [verifier, circuit_norm] using member
  ProverInput := ProvableVector fieldTriple 4
  hintTables := [⟨"access", 3, 0, 4⟩]

/-- All local constraints are polynomial. -/
theorem free : LookupFree ensemble.tables := by
  apply LookupFree.cons _ LookupFree.nil
  rw [Component.lookups_eq]
  simp only [Component.rowOperations, component, transition, transitionMain, circuit_norm]

/-- Decode the state and access on the six physical cells. -/
def decode (row : Array F) : Row F :=
  ((row[0]?.getD 0, row[1]?.getD 0, row[2]?.getD 0),
    row[3]?.getD 0, row[4]?.getD 0, row[5]?.getD 0)

/-- Endpoints carried by one physical transition. -/
def edge (row : Row F) : fieldTriple F × fieldTriple F :=
  (row.1, row.1.1 + 1, update row.1.2 row.2.1 row.2.2.2)

private def readRow (env : Environment F) : Row F :=
  ((env.get 0, env.get 1, env.get 2), env.get 3, env.get 4, env.get 5)

private theorem row_constraints (env : Environment F) :
    component.operations.ConstraintsHold env ↔ ValidRow (readRow env) := by
  rw [Component.constraintsHold_iff]
  simp only [Component.rowOperations, component, transition, transitionMain,
    circuit_norm, or_imp, forall_and, forall_eq]
  exact row_iff ..

private theorem row_messages (env : Environment F) :
    component.operations.interactionValuesWith state.toRaw env =
      [state.pulledValue (edge (readRow env)).1, state.pushedValue (edge (readRow env)).2] := by
  simp only [Operations.interactionValuesWith, Component.interactionsWith_eq,
    Component.rowOperations, component, transition, transitionMain, circuit_norm, update]
  simp only [AbstractInteraction.eval, ChannelInteraction.toRaw, circuit_norm,
    explicit_provable_type, readRow, edge, update]

private theorem verifier_messages (env : Environment F) :
    verifier.circuitOperations.interactionValuesWith state.toRaw env =
      [state.pushedValue (0, env.get 0, env.get 1),
       state.pulledValue (env.get 2, env.get 3, env.get 4)] := by
  simp [verifier, Operations.interactionValuesWith, circuit_norm,
    AbstractInteraction.eval, ChannelInteraction.toRaw, Channel.pushedValue, Channel.pulledValue,
    Channel.pulled, explicit_provable_type]

/-- The fields of all occupied rows, in their submitted order. -/
def decoded (w : EnsembleWitness ensemble) : List (Row F) :=
  w.tables.flatMap fun table => table.table.map decode

private theorem one_table (w : EnsembleWitness ensemble) :
    ∃ table, w.tables = [table] ∧ table.component = component := by
  have length : w.tables.length = 1 := w.same_length.symm
  obtain ⟨table, tables⟩ := List.length_eq_one_iff.mp length
  refine ⟨table, tables, ?_⟩
  have circuit := w.same_circuits 0 (by decide)
  simpa only [tables, ensemble, List.getElem_cons_zero] using circuit.symm

private theorem constraints_iff (w : EnsembleWitness ensemble) :
    w.Constraints ↔ ∀ row ∈ decoded w, ValidRow row := by
  obtain ⟨table, tables, same⟩ := one_table w
  change (∀ t ∈ w.tables, t.Constraints) ↔ _
  simp only [tables, List.mem_singleton, forall_eq, Table.Constraints, same, row_constraints,
    decoded, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_map]
  rfl

private theorem ledger (w : EnsembleWitness ensemble) :
    w.interactionsWith state.toRaw =
      state.transitionLedger (0, w.publicInput.1) w.publicInput.2 (decoded w) edge := by
  obtain ⟨table, tables, same⟩ := one_table w
  simp only [EnsembleWitness.interactionsWith, EnsembleWitness.verifierInteractionsWith,
    EnsembleWitness.toTables, Tables.interactionsWith, tables, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Table.interactionsWith, same, row_messages,
    decoded, Channel.transitionLedger, List.flatMap_map]
  rw [show ensemble.verifierOperations = verifier.circuitOperations from rfl, verifier_messages]
  rfl

/-- Emit one row per request with the current clock and the two pre-state cells. -/
def emit (s : fieldTriple F) : List Access → List (Row F)
  | [] => []
  | a :: rest => (s, a.code) :: emit (s.1 + 1, a.next s.2) rest

/-- The table contains exactly one row for each request. -/
@[simp] theorem length_emit (s : fieldTriple F) (events : List Access) :
    (emit s events).length = events.length := by
  induction events generalizing s with
  | nil => rfl
  | cons a rest ih => simp only [emit, List.length_cons, ih]

private theorem tick {t : F} (small : t.val < 4) : (t + 1).val = t.val + 1 := by
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]

private theorem next_eq {row : Row F} (ok : ValidRow row) :
    (edge row).2 = (row.1.1 + 1, (access row.2).next row.1.2) := by
  have h := update_code ok.2.2
  rw [ok.2.1] at h
  exact congrArg (row.1.1 + 1, ·) h

private theorem ordered {s final : fieldTriple F} {rows : List (Row F)}
    (walk : Multiset.Walk.IsWalk edge s final rows) (valid : ∀ row ∈ rows, ValidRow row)
    (bound : s.1.val ≤ 4) :
    ∃ events, rows = emit s events ∧ replay s.2 events = some final.2 ∧
      final.1.val = s.1.val + events.length ∧ final.1.val ≤ 4 := by
  induction rows generalizing s with
  | nil =>
    obtain rfl : s = final := walk
    exact ⟨[], rfl, rfl, rfl, bound⟩
  | cons row rest ih =>
    obtain ⟨source, tail⟩ := walk
    change row.1 = s at source
    subst s
    have ok := valid row (List.mem_cons_self ..)
    rw [next_eq ok] at tail
    have inc := tick ok.1
    obtain ⟨events, rfl, done, size, small⟩ :=
      ih tail (fun r hr => valid r (List.mem_cons_of_mem _ hr)) (by
        change (row.1.1 + 1).val ≤ 4
        rw [inc]
        exact ok.1)
    refine ⟨access row.2 :: events, ?_, ?_, ?_, small⟩
    · rw [emit, ok.2.1]
    · rw [replay, ite_eq_left ok.2.2]
      exact done
    · simp only [List.length_cons] at *
      rw [inc] at size
      omega

/-- Every occupied row participates once in one valid execution, including
its address, read result or write value, and both pre-state cells. -/
theorem recover {input : Header F} {w : EnsembleWitness ensemble} (valid : w.Valid .logUp input) :
    ∃ events, Interpretation machine boundary admissible input events ∧
      (decoded w).Perm (emit (0, input.1) events) := by
  obtain ⟨fit, rfl, constraints, balances⟩ := valid
  have validRows := (constraints_iff w).mp constraints
  have bal := EnsembleWitness.balancedChannels_of_balanced
    (EnsembleWitness.interactionsFit_of_heights fit) balances state.toRaw (List.mem_singleton_self _)
  change BalancedInteractions (w.interactionsWith state.toRaw) at bal
  rw [ledger, Channel.transitionLedger_balanced_iff] at bal
  have endpoints : Multiset.RankedGrounding.EndpointBalanced (decoded w : Multiset (Row F)) edge
      (0, w.publicInput.1) w.publicInput.2 := by
    simpa only [Multiset.RankedGrounding.EndpointBalanced, Multiset.map_coe, Multiset.cons_coe]
      using Multiset.coe_eq_coe.mpr bal
  obtain ⟨path, walk, all⟩ := Multiset.RankedGrounding.exists_exhaustiveTrail_of_endpointBalanced
    (decoded w : Multiset (Row F)) edge (fun s => s.1.val) _ _ endpoints (by
      intro row member
      have ok := validRows row (Multiset.mem_coe.mp member)
      change row.1.1.val < (row.1.1 + 1).val
      rw [tick ok.1]
      exact Nat.lt_succ_self _)
  have perm := (Multiset.coe_eq_coe.mp all).symm
  obtain ⟨events, rfl, done, size, bound⟩ :=
    ordered walk (fun row member => validRows row (perm.mem_iff.mpr member))
      (by change (0 : F).val ≤ 4; decide)
  simp only [ZMod.val_zero, Nat.zero_add] at size
  exact ⟨events, ⟨(replay_iff ..).mp done, size, size ▸ bound⟩, perm⟩


/-- An explicit list of access rows, also usable for adversarial tests. -/
def witnessOfRows (input : Header F) (rows : List (Row F)) (bounded : rows.length ≤ 4) :
    EnsembleWitness ensemble :=
  let data := component.inputData rows (.empty F)
  EnsembleWitness.ofTables ensemble
    [Table.build component rows data (.empty _) (bounded.trans (by decide))
      (by trivial) (component.inputData_consistent rows (.empty F))] input rfl

/-- The canonical Clean table builder preserves every supplied input. -/
theorem decoded_witnessOfRows (input : Header F) (rows : List (Row F)) (bounded : rows.length ≤ 4) :
    decoded (witnessOfRows input rows bounded) = rows := by
  let data := component.inputData rows (.empty F)
  have h := Table.build_inputs component rows data (.empty _) (bounded.trans (by decide))
    (by trivial) (component.inputData_consistent rows (.empty F)) (.empty F)
  change (Table.build component rows data (.empty _) (bounded.trans (by decide))
    (by trivial) (component.inputData_consistent rows (.empty F))).table.map decode ++ [] = rows
  rw [List.append_nil]
  exact h

private theorem emit_walk {s final : fieldTriple F} {events : List Access}
    (done : replay s.2 events = some final.2)
    (size : final.1.val = s.1.val + events.length) (bound : final.1.val ≤ 4) :
    (∀ row ∈ emit s events, ValidRow row) ∧
      Multiset.Walk.IsWalk edge s final (emit s events) := by
  induction events generalizing s with
  | nil =>
    have same : s.1 = final.1 := ZMod.val_injective _ size.symm
    exact ⟨nofun, Prod.ext same (Option.some.inj done)⟩
  | cons a rest ih =>
    rw [replay] at done
    split at done
    next enabled =>
      rw [List.length_cons] at size
      have small : s.1.val < 4 := by omega
      have head : ValidRow (s, a.code) := by
        rw [ValidRow, access_code]
        exact ⟨small, rfl, enabled⟩
      obtain ⟨rows, walk⟩ := ih (s := (s.1 + 1, a.next s.2)) done (by
        change final.1.val = (s.1 + 1).val + rest.length
        rw [tick small]
        omega)
      rw [emit, List.forall_mem_cons]
      refine ⟨⟨head, rows⟩, rfl, ?_⟩
      rw [next_eq head, access_code]
      exact walk
    next => contradiction

private theorem interaction_count (input : Header F) (rows : List (Row F)) :
    (state.transitionLedger (0, input.1) input.2 rows edge).length = 2 * rows.length + 2 := by
  simp only [Channel.transitionLedger, List.length_append, List.length_cons,
    List.length_nil, List.length_flatMap]
  induction rows with
  | nil => decide
  | cons row rest ih => simp_all only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Permuting a correct execution preserves all its row checks and the complete
signed ledger. The chronology is carried by messages, independent of physical order. -/
theorem valid_of_perm {input : Header F} {events : List Access} {w : EnsembleWitness ensemble}
    (run : Interpretation machine boundary admissible input events) (header : w.publicInput = input)
    (perm : (decoded w).Perm (emit (0, input.1) events)) : w.Valid .logUp input := by
  obtain ⟨trace, size, bound⟩ := run
  obtain ⟨ok, walk⟩ := emit_walk (s := (0, input.1)) (final := input.2)
    ((replay_iff ..).mpr trace) (by simpa only [ZMod.val_zero, Nat.zero_add] using size)
    (size.symm ▸ bound)
  refine ⟨(w.interactionsFit_iff .logUp).mpr ?_, header, (constraints_iff _).mpr
    (fun row member => ok row (perm.mem_iff.mp member)), ?_⟩
  · intro channel member
    obtain rfl := List.mem_singleton.mp (show channel ∈ [state.toRaw] from member)
    rw [ledger, interaction_count, perm.length_eq, length_emit]
    change decide (2 * events.length + 2 < 17) = true
    rw [decide_eq_true_eq]
    omega
  · intro channel member
    obtain rfl := List.mem_singleton.mp (show channel ∈ [state.toRaw] from member)
    change LogUpBalanced (w.interactionsWith state.toRaw)
    rw [ledger, header]
    apply BalancedInteractions.logUp_of_isBool
    · rw [Channel.transitionLedger_balanced_iff]
      have endpoints := Multiset.RankedGrounding.endpointBalanced_of_isWalk edge walk
      rw [← Multiset.coe_eq_coe.mpr perm] at endpoints
      exact Multiset.coe_eq_coe.mp (by
        simpa only [Multiset.RankedGrounding.EndpointBalanced, Multiset.map_coe, Multiset.cons_coe]
          using endpoints)
    · intro interaction occurs
      simp only [Channel.transitionLedger, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_flatMap] at occurs
      rcases occurs with (rfl | rfl) | ⟨row, _, rfl | rfl⟩ <;> exact Or.inr rfl

/-- Validate private events against both public endpoints before constructing rows. -/
def compile (input : Header F) (events : List Access) : Option (EnsembleWitness ensemble) :=
  if ok : replay input.1 events = some input.2.2 ∧ input.2.1.val = events.length ∧ events.length ≤ 4 then
    some (witnessOfRows input (emit (0, input.1) events) (by rw [length_emit]; exact ok.2.2))
  else none

/-- The chosen private events are the very events described by the emitted rows. -/
theorem compiled {input : Header F} {events : List Access} {w : EnsembleWitness ensemble}
    (built : compile input events = some w) :
    Interpretation machine boundary admissible input events ∧ w.Valid .logUp input ∧
      decoded w = emit (0, input.1) events := by
  unfold compile at built
  split at built
  next ok =>
    obtain rfl := Option.some.inj built
    have run : Interpretation machine boundary admissible input events := ⟨(replay_iff ..).mp ok.1, ok.2⟩
    refine ⟨run, valid_of_perm run rfl ?_, decoded_witnessOfRows ..⟩
    rw [decoded_witnessOfRows]
  next => contradiction

/-- The bounded machine and AIR agree on every accepted execution. -/
def realizes : Realizes machine ensemble .logUp boundary admissible where
  sound := by
    rintro _ _ _ ⟨fit, w, rfl, rfl, rows, channels⟩
    obtain ⟨events, run, _⟩ := recover (w := w) ⟨fit, rfl, rows, channels⟩
    exact ⟨events, run⟩
  compiler := {
    compile := compile
    sound := fun _ _ _ built => ⟨(compiled built).1, (compiled built).2.1⟩
    complete := by
      rintro input events ⟨run, count⟩
      have ok : replay input.1 events = some input.2.2 := (replay_iff ..).mpr run
      exact ⟨_, dite_eq_left ⟨ok, count⟩⟩
  }


/-- Sort occupied accesses by clock. A duplicate clock would make tie breaking
ambiguous, but strict progress excludes it from every valid table. -/
def chronology (rows : List (Row F)) : List Access :=
  (rows.mergeSort (fun a b => a.1.1.val ≤ b.1.1.val)).map fun row => access row.2

private theorem events_of_emit (s : fieldTriple F) (events : List Access) :
    (emit s events).map (fun row => access row.2) = events := by
  induction events generalizing s with
  | nil => rfl
  | cons a rest ih => simp only [emit, List.map_cons, access_code, ih]

/-- Sorting the physical rows recovers the actual operations, including all read results. -/
theorem chronology_eq {input : Header F} {events : List Access} {rows : List (Row F)}
    (run : Interpretation machine boundary admissible input events)
    (perm : rows.Perm (emit (0, input.1) events)) : chronology rows = events := by
  obtain ⟨trace, size, bound⟩ := run
  obtain ⟨ok, walk⟩ := emit_walk (s := (0, input.1)) (final := input.2)
    ((replay_iff ..).mpr trace) (by simpa only [ZMod.val_zero, Nat.zero_add] using size)
    (size.symm ▸ bound)
  have strict := Multiset.RankedGrounding.sourceRanks_pairwise_of_isWalk edge
    (fun s => s.1.val) walk (by
      intro row member
      change row.1.1.val < (row.1.1 + 1).val
      rw [tick (ok row member).1]
      exact Nat.lt_succ_self _)
  have unique := List.inj_on_of_nodup_map (show
      ((emit (0, input.1) events).map (fun row => row.1.1.val)).Nodup from strict.imp ne_of_lt)
  let le := fun a b : Row F => decide (a.1.1.val ≤ b.1.1.val)
  have same := (List.mergeSort_perm rows le).trans perm
  have sorted : rows.mergeSort le = emit (0, input.1) events := by
    apply same.eq_of_pairwise (le := fun a b => a.1.1.val ≤ b.1.1.val)
    · exact fun _ _ a b ab ba => unique (same.mem_iff.mp a) b (Nat.le_antisymm ab ba)
    · have ordered := List.pairwise_mergeSort (le := le)
        (by simp only [le, decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
        (by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total ..) rows
      simpa only [le, decide_eq_true_eq] using ordered
    · exact (List.pairwise_map.mp strict).imp Nat.le_of_lt
  unfold chronology
  rw [sorted]
  exact events_of_emit _ _

end Air.Flat.MemoryExample
