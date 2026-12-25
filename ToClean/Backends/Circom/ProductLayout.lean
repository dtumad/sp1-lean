/-
Authors: Devon Tuma
-/
module

public import ToClean.Backends.Circom.ProductWitness

/-! # Signal order in Clean's arithmetic compiler

Clean's symbolic lowering can absorb an affine term into a product definition.
The fresh wire is the final term on the right, with coefficient one. The proof
tracks this order even for unsatisfied assertions, whose rows still need a layout.
For satisfying inputs, Clean's `processOps_complete` provides the mathematical
witness. The computed array agrees with that witness on every allocated signal.
-/

@[expose] public section

namespace Backends.Circom.ProductWitness

open Clean

variable {F : Type} [FiniteField F] {base : ℕ}

private theorem bind_ok {α β : Type} {act : Except String α}
    {k : α → Except String β} {result : β} (ok : (act >>= k) = .ok result) :
    ∃ x, act = .ok x ∧ k x = .ok result := by
  cases act with
  | error msg => simp [bind, Except.bind] at ok
  | ok x => exact ⟨x, rfl, ok⟩

omit [FiniteField F] in
private theorem lcNil {n : ℕ} : LCBelow n ([] : LinComb F) := fun _ _ h => by cases h

omit [FiniteField F] in
private theorem prodsNil {n : ℕ} : ProdsBelow n ([] : List (F × LinComb F × LinComb F)) :=
  fun _ _ _ h => by cases h

omit [FiniteField F] in
private theorem lcCons {n i : ℕ} {k : F} {lc : LinComb F} (lt : i < n) (ok : LCBelow n lc) :
    LCBelow n ((i, k) :: lc) := by
  intro j c mem
  rcases List.mem_cons.mp mem with head | tail
  · rw [(Prod.mk.inj head).1]; exact lt
  · exact ok j c tail

/-- Clean's merge puts an allocation after all the terms it depends on. -/
private theorem freshLast {n : ℕ} {lc : LinComb F} (old : LCBelow n lc) :
    addLinCombs [(n, (1 : F))] lc = lc ++ [(n, 1)] := by
  induction lc with
  | nil => simp [addLinCombs]
  | cons x xs ih =>
    obtain ⟨i, c⟩ := x
    have lt := old i c (List.mem_cons_self ..)
    rw [addLinCombs, ite_eq_right (Nat.not_lt_of_ge lt.le), ite_eq_right (Ne.symm lt.ne),
      ih (fun j k h => old j k (.tail _ h)), List.cons_append]

private theorem scheduleProducts {s : FlattenState F} (prior : Scheduled base s)
    (ps : List (F × LinComb F × LinComb F)) (ok : ProdsBelow s.nextSignal ps) :
    Scheduled base (prodDefRows ps s).2 ∧
      LCBelow (prodDefRows ps s).2.nextSignal (prodDefRows ps s).1 := by
  induction ps generalizing s with
  | nil => exact ⟨prior, lcNil⟩
  | cons x xs ih =>
    obtain ⟨k, a, b⟩ := x
    obtain ⟨left, right⟩ := ok k a b (List.mem_cons_self ..)
    let t : FlattenState F :=
      { nextSignal := s.nextSignal + 1
        constraints := defRow k a b s.nextSignal :: s.constraints }
    have first : Scheduled base t :=
      .assign prior (lcBelow_scaleLinComb (k := k) left) right lcNil
    have rest : ProdsBelow t.nextSignal xs := prodsBelow_mono (Nat.le_succ s.nextSignal)
      (fun c l r mem => ok c l r (.tail _ mem))
    obtain ⟨last, acc⟩ := ih first rest
    exact ⟨last, lcCons (prodDefRows_mono xs t).1 acc⟩

/-- Both operand materialization and assertion lowering allocate wires for all but
the last product and combine those wires with the original affine part. -/
private theorem scheduleInit {s : FlattenState F} (prior : Scheduled base s)
    {lin : LinComb F} (linOk : LCBelow s.nextSignal lin)
    {x : F × LinComb F × LinComb F} {xs : List (F × LinComb F × LinComb F)}
    (ok : ProdsBelow s.nextSignal (x :: xs)) :
    let sp := splitLastCons x xs
    let result := prodDefRows sp.1 s
    Scheduled base result.2 ∧ LCBelow result.2.nextSignal sp.2.2.1 ∧
      LCBelow result.2.nextSignal sp.2.2.2 ∧
      LCBelow result.2.nextSignal (addLinCombs lin result.1) := by
  intro sp result
  have decomp : x :: xs = sp.1 ++ [sp.2] := (splitLastCons_eq x xs).symm
  rw [decomp] at ok
  obtain ⟨last, acc⟩ := scheduleProducts prior sp.1
    (fun c l r mem => ok c l r (List.mem_append_left _ mem))
  obtain ⟨left, right⟩ := ok sp.2.1 sp.2.2.1 sp.2.2.2 (List.mem_append_right _ (List.mem_cons_self ..))
  have le := (prodDefRows_mono sp.1 s).1
  exact ⟨last, lcBelow_mono le left, lcBelow_mono le right,
    lcBelow_addLinCombs (lcBelow_mono le linOk) acc⟩

private theorem scheduleOperand {s : FlattenState F} (prior : Scheduled base s)
    {a : SymResult F} (ok : SymBelow s.nextSignal a) :
    Scheduled base (symOperand a s).2 ∧ LCBelow (symOperand a s).2.nextSignal (symOperand a s).1 := by
  unfold symOperand
  cases hp : a.prods with
  | nil => exact ⟨prior, ok.1⟩
  | cons p ps =>
    dsimp only
    have products := ok.2
    rw [hp] at products
    obtain ⟨last, left, right, lin⟩ := scheduleInit prior ok.1 products
    have old := lcBelow_scaleLinComb (k := -1) lin
    refine ⟨?_, lcCons (Nat.lt_succ_self _) lcNil⟩
    unfold absorbingDefRow
    rw [freshLast old]
    exact .assign last (lcBelow_scaleLinComb left) right old

private theorem scheduleAcc (vm : VarMap) (one : 0 < base)
    (signals : ∀ v sig, signalOfVar vm v = .ok sig → sig < base) :
    ∀ (e : Expression F) (lin : LinComb F) (ps : List (F × LinComb F × LinComb F))
      (s t : FlattenState F) (lc : LinComb F) (prods : List (F × LinComb F × LinComb F)),
      symExprAcc vm e lin ps s = .ok (lc, prods, t) →
      Scheduled base s → LCBelow s.nextSignal lin → ProdsBelow s.nextSignal ps →
      Scheduled base t ∧ LCBelow t.nextSignal lc ∧ ProdsBelow t.nextSignal prods
  | .var i, _, _, _, _, _, _, built, prior, linOk, psOk => by
    unfold symExprAcc at built
    obtain ⟨sig, resolved, built⟩ := bind_ok built
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at built
    obtain ⟨rfl, rfl, rfl⟩ := built
    exact ⟨prior, lcCons ((signals _ _ resolved).trans_le prior.le) linOk, psOk⟩
  | .const c, _, _, _, _, _, _, built, prior, linOk, psOk => by
    simp only [symExprAcc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at built
    obtain ⟨rfl, rfl, rfl⟩ := built
    refine ⟨prior, ?_, psOk⟩
    split
    · exact linOk
    · exact lcCons (one.trans_le prior.le) linOk
  | .add a b, lin, ps, s, t, lc, prods, built, prior, linOk, psOk => by
    unfold symExprAcc at built
    obtain ⟨⟨la, pa, sa⟩, ha, built⟩ := bind_ok built
    obtain ⟨mid, left, terms⟩ := scheduleAcc vm one signals a lin ps s sa la pa ha prior linOk psOk
    exact scheduleAcc vm one signals b la pa sa t lc prods built mid left terms
  | .mul a b, _, _, s, _, _, _, built, prior, linOk, psOk => by
    unfold symExprAcc at built
    obtain ⟨⟨la, pa, sa⟩, ha, built⟩ := bind_ok built
    obtain ⟨⟨lb, pb, sb⟩, hb, built⟩ := bind_ok built
    simp only [pure, Except.pure] at built
    obtain ⟨first, al, ap⟩ := scheduleAcc vm one signals a [] [] s sa la pa ha prior lcNil prodsNil
    obtain ⟨second, bl, bp⟩ := scheduleAcc vm one signals b [] [] sa sb lb pb hb first lcNil prodsNil
    have ab := (symExprAcc_mono vm b [] [] sa sb lb pb hb).1
    have le := (symExprAcc_mono vm a [] [] s sa la pa ha).1.trans ab
    have carried := lcBelow_mono le linOk
    have terms := prodsBelow_mono le psOk
    set x : SymResult F := ⟨normalizeLinComb la, pa.reverse⟩
    set y : SymResult F := ⟨normalizeLinComb lb, pb.reverse⟩
    have left : SymBelow sb.nextSignal x := symBelow_mono ab
      ⟨lcBelow_normalizeLinComb al, prodsBelow_reverse ap⟩
    have right : SymBelow sb.nextSignal y := ⟨lcBelow_normalizeLinComb bl, prodsBelow_reverse bp⟩
    cases hx : symConst? x with
    | some k =>
      simp only [hx] at built
      split_ifs at built <;> simp only [Except.ok.injEq, Prod.mk.injEq] at built <;>
        obtain ⟨rfl, rfl, rfl⟩ := built
      · exact ⟨second, carried, terms⟩
      · exact ⟨second, lcBelow_pushScaledLin right.1 carried, prodsBelow_pushScaledProds right.2 terms⟩
    | none =>
      cases hy : symConst? y with
      | some k =>
        simp only [hx, hy] at built
        split_ifs at built <;> simp only [Except.ok.injEq, Prod.mk.injEq] at built <;>
          obtain ⟨rfl, rfl, rfl⟩ := built
        · exact ⟨second, carried, terms⟩
        · exact ⟨second, lcBelow_pushScaledLin left.1 carried, prodsBelow_pushScaledProds left.2 terms⟩
      | none =>
        simp only [hx, hy, Except.ok.injEq, Prod.mk.injEq] at built
        obtain ⟨rfl, rfl, rfl⟩ := built
        have firstLe := (symOperand_mono x sb).1
        have secondLe := (symOperand_mono y (symOperand x sb).2).1
        obtain ⟨sx, lx⟩ := scheduleOperand second left
        obtain ⟨sy, ly⟩ := scheduleOperand sx (symBelow_mono firstLe right)
        refine ⟨sy, lcBelow_mono (firstLe.trans secondLe) carried, ?_⟩
        intro c l r mem
        rcases List.mem_cons.mp mem with head | tail
        · simp only [Prod.mk.injEq] at head
          obtain ⟨_, rfl, rfl⟩ := head
          exact ⟨lcBelow_mono secondLe lx, ly⟩
        · exact prodsBelow_mono (firstLe.trans secondLe) terms c l r tail

private theorem scheduleCheck {s : FlattenState F} {row : Constraint F}
    (one : 0 < base) (prior : Scheduled base s) (ok : ConstraintBelow s.nextSignal row) :
    Scheduled base (addRow row s) := by
  have unsat : ConstraintBelow s.nextSignal (unsatRow (F := F)) :=
    ⟨lcNil, lcNil, lcCons (one.trans_le prior.le) lcNil⟩
  rcases row with ⟨l, r, c⟩
  unfold addRow
  dsimp only
  cases constOf? l with
  | none => exact .check prior ok
  | some a =>
    cases constOf? r with
    | none => exact .check prior ok
    | some b =>
      cases constOf? c with
      | none => exact .check prior ok
      | some d =>
        dsimp only
        split
        · exact prior
        · exact .check prior unsat

private theorem scheduleAssert (vm : VarMap) (one : 0 < base)
    (signals : ∀ v sig, signalOfVar vm v = .ok sig → sig < base)
    {e : Expression F} {s t : FlattenState F}
    (built : lowerAssert vm e s = .ok t) (prior : Scheduled base s) : Scheduled base t := by
  unfold lowerAssert at built
  obtain ⟨⟨a, mid⟩, lowered, built⟩ := bind_ok built
  simp only [pure, Except.pure] at built
  have ready : Scheduled base mid ∧ SymBelow mid.nextSignal a := by
    unfold symExpr at lowered
    obtain ⟨⟨lin, ps, st⟩, raw, lowered⟩ := bind_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    obtain ⟨sched, lc, prods⟩ :=
      scheduleAcc vm one signals e [] [] s st lin ps raw prior lcNil prodsNil
    exact ⟨sched, lcBelow_normalizeLinComb lc, prodsBelow_reverse prods⟩
  obtain ⟨sched, lin, ps⟩ := ready
  cases hp : a.prods with
  | nil =>
    simp only [hp, Except.ok.injEq] at built
    subst t
    exact scheduleCheck one sched ⟨lin, lcCons (one.trans_le sched.le) lcNil, lcNil⟩
  | cons p rest =>
    rw [hp] at ps
    cases rest with
    | nil =>
      simp only [hp, Except.ok.injEq] at built
      subst t
      have factors := ps p.1 p.2.1 p.2.2 (List.mem_cons_self ..)
      exact scheduleCheck one sched (constraintBelow_prodRow factors.1 factors.2 lin)
    | cons q tail =>
      simp only [hp, Except.ok.injEq] at built
      subst t
      obtain ⟨last, left, right, terms⟩ := scheduleInit sched lin ps
      exact scheduleCheck one last (constraintBelow_prodRow left right terms)

private theorem scheduleOps (vm : VarMap) (one : 0 < base)
    (signals : ∀ v sig, signalOfVar vm v = .ok sig → sig < base)
    (ops : List (FlatOperation F)) {s : FlattenState F} {rows : List (Constraint F)} {next : ℕ}
    (built : processOps vm ops s = .ok (rows, next)) (prior : Scheduled base s) :
    Scheduled base { nextSignal := next, constraints := rows } := by
  induction ops generalizing s with
  | nil =>
    simp only [processOps, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at built
    obtain ⟨rfl, rfl⟩ := built
    exact prior
  | cons op rest ih =>
    cases op with
    | lookup | interact => simp [processOps] at built
    | witness => exact ih built prior
    | assert e =>
      unfold processOps at built
      obtain ⟨t, head, built⟩ := bind_ok built
      exact ih built (scheduleAssert vm one signals head prior)

/-- A successful arithmetic compilation resolves the variables it visits. Bounding
the successful lookups suffices for wire order, including on contradictory assertions. -/
theorem processOps_layout (vm : VarMap) (ops : List (FlatOperation F)) (n : ℕ)
    (one : 0 < n) (signals : ∀ v sig, signalOfVar vm v = .ok sig → sig < n)
    {rows : List (Constraint F)} {next : ℕ}
    (built : processOps vm ops { nextSignal := n } = .ok (rows, next)) :
    Scheduled n { nextSignal := next, constraints := rows } :=
  scheduleOps vm one signals ops built .start

/-- A scheduled compiler output yields the exact signal count on arbitrary inputs.
Any satisfying completion of the base agrees with the computed array. -/
theorem extend?_complete (vm : VarMap) (ops : List (FlatOperation F)) (a : Array F)
    (one : 0 < a.size) (signals : ∀ v sig, signalOfVar vm v = .ok sig → sig < a.size)
    {rows : List (Constraint F)} {next : ℕ}
    (built : processOps vm ops { nextSignal := a.size } = .ok (rows, next)) :
    ∃ out, extend? vm ops a = some out ∧ Extends a out ∧ out.size = next ∧
      ∀ w : ℕ → F, (∀ i < a.size, w i = read a i) →
        (∀ row ∈ rows, Constraint.Holds w row) → ∀ i < next, w i = read out i := by
  obtain ⟨out, filled, preserves, size, agrees⟩ :=
    (processOps_layout vm ops a.size one signals built).fill?_complete a
  change fill? a rows = some out at filled
  change out.size = next at size
  refine ⟨out, ?_, preserves, size, ?_⟩
  · simp [extend?, built, Except.toOption, filled, size]
  · intro w same holds
    rw [← size]
    exact agrees w same holds

/-- The executable extension satisfies every compiled equation when the input and
local witnesses satisfy the Clean constraints. -/
theorem extend_satisfies (vm : VarMap) (ops : List (FlatOperation F)) (a : Array F)
    (one : a[0]? = some 1) (signals : ∀ v sig, signalOfVar vm v = .ok sig → sig < a.size)
    {env : Environment F} (agree : ∀ v sig, signalOfVar vm v = .ok sig → read a sig = env.get v)
    (valid : FlatOperation.ConstraintsHoldFlat env ops)
    {rows : List (Constraint F)} {next : ℕ}
    (built : processOps vm ops { nextSignal := a.size } = .ok (rows, next)) :
    ∃ out, extend? vm ops a = some out ∧ Extends a out ∧ out.size = next ∧ Sat (read out) rows := by
  have pos := (Array.getElem?_eq_some_iff.mp one).1
  have unit : read a 0 = 1 := by simp [read, one]
  have layout := processOps_layout vm ops a.size pos signals built
  obtain ⟨out, filled, preserves, size, agrees⟩ := extend?_complete vm ops a pos signals built
  obtain ⟨w, same, sat⟩ := processOps_complete vm env a.size pos signals
    ops { nextSignal := a.size } rows next built le_rfl (fun _ h => by cases h)
    (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp valid).1
    (read a) unit agree (fun _ h => by cases h)
  have equal := agrees w same sat
  refine ⟨out, filled, preserves, size, ?_, fun row mem =>
    (holds_congr_below (layout.bounded row mem) equal).mp (sat row mem)⟩
  exact (equal 0 (pos.trans_le layout.le)).symm.trans ((same 0 pos).trans unit)

/-- Clean's O0 export uses the original signal numbers and deduplicates in program order. -/
theorem compileConstraintsFromPlan_rows {plan : CircuitPlan F} {cc : CompiledConstraints F}
    (built : compileConstraintsFromPlan plan = .ok cc) :
    ∃ rows, processOps plan.vm plan.flatOps
        { nextSignal := 1 + plan.vm.numInputs + plan.witnessCount } = .ok (rows, cc.nVars) ∧
      cc.constraints = dedupConstraints rows.reverse := by
  unfold compileConstraintsFromPlan at built
  obtain ⟨⟨rows, n⟩, raw, built⟩ := bind_ok built
  simp only [pure, Except.pure, Except.ok.injEq] at built
  subst cc
  exact ⟨rows, raw, rfl⟩

private theorem plan_signals {plan : CircuitPlan F} (valid : ValidPlan plan) :
    ∀ v sig, signalOfVar plan.vm v = .ok sig → sig < 1 + plan.vm.numInputs + plan.witnessCount := by
  intro v sig lookup
  have := (valid.sig_bounds v sig lookup).2
  omega

/-- Every row of a successful O0 export refers only to allocated wires, even when
the circuit is unsatisfiable. The source prefix fits in the exported width. -/
theorem compileConstraintsFromPlan_layout {plan : CircuitPlan F} {cc : CompiledConstraints F}
    (valid : ValidPlan plan) (built : compileConstraintsFromPlan plan = .ok cc) :
    1 + plan.vm.numInputs + plan.witnessCount ≤ cc.nVars ∧
      ∀ row ∈ cc.constraints, ConstraintBelow cc.nVars row := by
  obtain ⟨rows, raw, emitted⟩ := compileConstraintsFromPlan_rows built
  have layout := processOps_layout plan.vm plan.flatOps (1 + plan.vm.numInputs + plan.witnessCount)
    (by omega) (plan_signals valid) raw
  refine ⟨layout.le, ?_⟩
  intro row mem
  rw [emitted, dedupConstraints] at mem
  rcases mem_dedupConstraintsAux_sub mem with impossible | before
  · cases impossible
  · exact layout.bounded row (List.mem_reverse.mp before)

/-- The executable extension agrees with the O0 export, including its exact width.
The source array is in the signal order specified by the validated plan. -/
theorem extend_plan_satisfies {plan : CircuitPlan F} {cc : CompiledConstraints F}
    (valid : ValidPlan plan) (built : compileConstraintsFromPlan plan = .ok cc)
    (a : Array F) (size : a.size = 1 + plan.vm.numInputs + plan.witnessCount) (one : a[0]? = some 1)
    {env : Environment F} (agree : ∀ v sig, signalOfVar plan.vm v = .ok sig → read a sig = env.get v)
    (holds : FlatOperation.ConstraintsHoldFlat env plan.flatOps) :
    ∃ out, extend? plan.vm plan.flatOps a = some out ∧ Extends a out ∧
      out.size = cc.nVars ∧ Sat (read out) cc.constraints := by
  obtain ⟨rows, raw, emitted⟩ := compileConstraintsFromPlan_rows built
  rw [← size] at raw
  have signals : ∀ v sig, signalOfVar plan.vm v = .ok sig → sig < a.size := by
    rw [size]
    exact plan_signals valid
  obtain ⟨out, filled, preserves, count, sat⟩ :=
    extend_satisfies plan.vm plan.flatOps a one signals agree holds raw
  refine ⟨out, filled, preserves, count, ?_⟩
  rw [emitted, sat_dedupConstraints_iff]
  exact ⟨sat.1, fun row mem => sat.2 row (List.mem_reverse.mp mem)⟩

omit [FiniteField F] in
private theorem scanWitnessStats_length (ops : List (FlatOperation F)) :
    (scanWitnessStats ops).1 = FlatOperation.localLength ops := by
  unfold scanWitnessStats
  rw [← Nat.zero_add (FlatOperation.localLength ops)]
  change _ = ((0, 0, false) : ℕ × ℕ × Bool).1 + _
  generalize (0, 0, false) = acc
  induction ops generalizing acc with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons, ih]
    rcases acc with ⟨count, steps, native⟩
    cases op with
    | witness n wit => cases wit <;> exact Nat.add_assoc count n _
    | assert | lookup | interact => rfl

-- Successful preparation reaches the continuation of every validation guard.
private theorem after_guard {α : Type} {p : Prop} [Decidable p]
    {message : String} {next : Except String α} {result : α}
    (ok : (if p then .error message else next) = .ok result) : next = .ok result := by
  split at ok
  · contradiction
  · exact ok

private theorem assertionPlan_data {caller : String} {prime n words priv : ℕ}
    {names : List String} {ops : List (FlatOperation F)} {plan : CircuitPlan F}
    (prepared : prepareCircuitPlanFromFlat caller prime n names [] ops words priv = .ok plan) :
    plan.witnessCount = FlatOperation.localLength ops ∧
    plan.vm.varToSignal = buildVarToSignal (n + plan.witnessCount) n [] plan.prvInputVars ∧
    resolvePrivateInputs caller n priv [] = .ok plan.prvInputVars := by
  unfold prepareCircuitPlanFromFlat at prepared
  dsimp only at prepared
  repeat replace prepared := after_guard prepared
  obtain ⟨vars, resolved, prepared⟩ := bind_ok prepared
  replace prepared := after_guard prepared
  obtain ⟨_, _, prepared⟩ := bind_ok prepared
  simp only [pure, Except.pure, Except.ok.injEq] at prepared
  subst plan
  exact ⟨scanWitnessStats_length ops, rfl, resolved⟩

/-- Without output variables, Clean puts the local witnesses in source order after
all the inputs. Their positions are independent of the public/private input split. -/
private theorem localSignal {n m : ℕ} {priv : List ℕ} (distinct : priv.Nodup)
    (inside : ∀ v ∈ priv, v < n) {i : ℕ} (start : n ≤ i) (stop : i < n + m) :
    (buildVarToSignal (n + m) n [] priv)[i]? = some (1 + i) := by
  let order := signalOrder (n + m) n [] priv
  obtain ⟨nodup, mem, len⟩ := signalOrder_spec (Nat.le_add_right n m)
    (List.nodup_nil (α := ℕ)) (fun v h => by cases h) distinct inside
  let inputs := ((List.range n).filter fun v =>
    !(markFlags (Array.replicate n false) priv).getD v false) ++ priv
  have shape : order = inputs ++ (List.range m).map (n + ·) := by
    simp only [order, signalOrder, inputs, markFlags, List.nil_append, Nat.add_sub_cancel_left]
    congr 1
    rw [List.filter_eq_self]
    intro v hv
    by_cases h : v < n + m <;> simp [Array.getD_eq_getD_getElem?, h]
  change order.length = n + m at len
  have count : inputs.length = n := by
    rw [shape, List.length_append, List.length_map, List.length_range] at len
    exact Nat.add_right_cancel len
  have bound : ∀ v ∈ order, v < (Array.replicate (n + m) 0).size := by
    intro v hv
    rw [Array.size_replicate]
    exact (mem v).mp hv
  have lt : i < order.length := by rwa [len]
  have atIndex := fillSignals_getElem?_index _ 1 order nodup bound i lt
  have idAt : order[i] = i := by
    simp only [shape]
    rw [List.getElem_append_right (count.trans_le start)]
    simp [count, Nat.add_sub_of_le start]
  rw [idAt] at atIndex
  exact atIndex

/-- An outputs-free assertion with the private inputs at the end uses the original
input and witness array, shifted one place to reserve signal zero for the constant. -/
theorem assertionPlan_layout {caller : String} {prime n words priv : ℕ}
    {names : List String} {ops : List (FlatOperation F)} {plan : CircuitPlan F}
    (prepared : prepareCircuitPlanFromFlat caller prime n names [] ops words priv = .ok plan) :
    plan.witnessCount = FlatOperation.localLength ops ∧
    ∀ v < n + FlatOperation.localLength ops, signalOfVar plan.vm v = .ok (v + 1) := by
  obtain ⟨_, _, _, _, _, suffix⟩ := prepareCircuitPlanFromFlat_valid prepared
  obtain ⟨count, table, resolved⟩ := assertionPlan_data prepared
  refine ⟨count, ?_⟩
  intro v hv
  rw [Nat.add_comm v]
  rcases lt_or_ge v n with input | localVar
  · exact (suffix rfl).2.2 v input
  rw [← count] at hv
  obtain ⟨distinct, inside, _⟩ := resolvePrivateInputs_ok resolved
  simp only [signalOfVar, table, localSignal distinct inside localVar hv, pure, Except.pure]

/-- On the same layout, every successful variable lookup has the expected shift. -/
theorem assertionPlan_signal {caller : String} {prime n words priv v sig : ℕ}
    {names : List String} {ops : List (FlatOperation F)} {plan : CircuitPlan F}
    (prepared : prepareCircuitPlanFromFlat caller prime n names [] ops words priv = .ok plan)
    (lookup : signalOfVar plan.vm v = .ok sig) : sig = v + 1 := by
  obtain ⟨valid, _, inputs, _⟩ := prepareCircuitPlanFromFlat_valid prepared
  obtain ⟨count, signal⟩ := assertionPlan_layout prepared
  have lt : v < plan.vm.varToSignal.size := by
    unfold signalOfVar at lookup
    cases atIndex : plan.vm.varToSignal[v]? with
    | none => simp [atIndex] at lookup
    | some idx => exact (Array.getElem?_eq_some_iff.mp atIndex).1
  rw [valid.size_eq, inputs, count] at lt
  exact Except.ok.inj (lookup.symm.trans (signal v lt))

end Backends.Circom.ProductWitness
