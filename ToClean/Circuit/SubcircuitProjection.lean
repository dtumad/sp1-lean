module

public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Loops

/-! # Assertion and lookup lists across a general subcircuit boundary

Clean already exposes `GeneralFormalCircuit.toSubcircuit_interactions`. The corresponding
assertion, lookup, and full flat-operation equalities are missing. These companions cover
ordinary, hint-bearing, and assertion subcircuits, letting a component extension preserve
the original algebra without unfolding a proof-bearing subcircuit inside its consumer. They are
intended for the same upstream module and require no application-specific assumptions.
Bind projections retain the exact witness offset and list order. Their membership lemmas let a
consumer select one assertion or subcircuit while leaving the rest of the circuit folded.
Flattening and loop projections compose these lists. Channel exposures compose over list append.
-/

@[expose] public section

open Clean

variable {F : Type} [FiniteField F]
variable {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]

namespace Clean.Circuit

variable {α β : Type}

/-- The continuation contributes its constraints at the first free witness offset. -/
theorem bind_constraints_eq (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ) :
    ((left >>= right).operations offset).constraints =
      (left.operations offset).constraints ++
      ((right (left.output offset)).operations (offset + left.localLength offset)).constraints := by
  rw [bind_operations_eq, Operations.constraints_append]

/-- Bind preserves the ordered subcircuit occurrences with their exact starting offsets. -/
theorem bind_subcircuits_eq (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ) :
    ((left >>= right).operations offset).subcircuits =
      (left.operations offset).subcircuits ++
      ((right (left.output offset)).operations (offset + left.localLength offset)).subcircuits := by
  rw [bind_operations_eq, Operations.subcircuits_append]

/-- Channel filtering preserves the order of the two circuits' interactions. -/
theorem bind_interactionsWith_eq (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ)
    (channel : RawChannel F) :
    ((left >>= right).operations offset).interactionsWith channel =
      (left.operations offset).interactionsWith channel ++
      ((right (left.output offset)).operations (offset + left.localLength offset)).interactionsWith channel := by
  rw [bind_operations_eq, Operations.interactionsWith_append]

variable {left : Circuit F α} {right : α → Circuit F β} {offset : ℕ}
variable {e : Expression F} {s : (n : ℕ) ×' Subcircuit F n}

/-- Keep a constraint from the prefix of a bind. -/
theorem mem_constraints_bind_left (h : e ∈ (left.operations offset).constraints) :
    e ∈ ((left >>= right).operations offset).constraints := by
  rw [bind_constraints_eq]
  exact List.mem_append_left _ h

/-- Keep a constraint from the continuation of a bind. -/
theorem mem_constraints_bind_right
    (h : e ∈ ((right (left.output offset)).operations (offset + left.localLength offset)).constraints) :
    e ∈ ((left >>= right).operations offset).constraints := by
  rw [bind_constraints_eq]
  exact List.mem_append_right _ h

/-- Keep a subcircuit occurrence from the prefix of a bind. -/
theorem mem_subcircuits_bind_left (h : s ∈ (left.operations offset).subcircuits) :
    s ∈ ((left >>= right).operations offset).subcircuits := by
  rw [bind_subcircuits_eq]
  exact List.mem_append_left _ h

/-- Keep a subcircuit occurrence from the continuation of a bind. -/
theorem mem_subcircuits_bind_right
    (h : s ∈ ((right (left.output offset)).operations (offset + left.localLength offset)).subcircuits) :
    s ∈ ((left >>= right).operations offset).subcircuits := by
  rw [bind_subcircuits_eq]
  exact List.mem_append_right _ h

end Clean.Circuit

namespace Clean.Operations

/-- Full nested constraint satisfaction distributes over operation concatenation. This is the
`Operations.ConstraintsHold` counterpart of Clean's flat-list `constraintsHold_append`. -/
theorem constraintsHold_append (env : Environment F)
    (left right : Operations F) :
    (left ++ right).ConstraintsHold env ↔
      left.ConstraintsHold env ∧ right.ConstraintsHold env := by
  simp only [Operations.ConstraintsHold, Operations.constraints_append,
    Operations.lookups_append, List.forall_mem_append]
  tauto

/-- Full parent constraints restrict to the flattened constraints of any retained subcircuit.
The parent may contain additional assertions, lookups and witnesses. -/
theorem constraintsHoldFlat_subcircuit_of_mem (env : Environment F)
    (ops : Operations F) {n : ℕ} (sub : Subcircuit F n)
    (subMem : ⟨n, sub⟩ ∈ ops.subcircuits) (constraints : ops.ConstraintsHold env) :
    FlatOperation.ConstraintsHoldFlat env sub.ops.toFlat := by
  rw [FlatOperation.constraintsHoldFlat_iff_forall_mem]
  have allConstraints := Operations.forall_constraints_iff.mp constraints.1
  have allLookups := Operations.forall_lookups_iff.mp constraints.2
  exact ⟨allConstraints.2 _ subMem, allLookups.2 _ subMem⟩

/-- Parent constraints restrict to the `main` operation list of any retained
`GeneralFormalCircuit` boundary.  This is the folded constraint analogue of
`channelGuarantees_subcircuit_of_mem`; callers need not unfold the completed subcircuit record. -/
theorem constraintsHold_generalSubcircuit_of_mem {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (env : Environment F) (ops : Operations F)
    (circuit : GeneralFormalCircuit F Input Output)
    (input : Var Input F) (offset : ℕ)
    (subMem : ⟨offset, circuit.toSubcircuit offset input⟩ ∈ ops.subcircuits)
    (constraints : ops.ConstraintsHold env) :
    ((circuit.main input).operations offset).ConstraintsHold env := by
  have nested := constraintsHoldFlat_subcircuit_of_mem env ops
    (circuit.toSubcircuit offset input) subMem constraints
  rwa [GeneralFormalCircuit.toSubcircuit, GeneralFormalCircuit.toWithHint,
    GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat,
    Circuit.constraintsHold_toFlat_iff] at nested

/-- Parent constraints restrict to the `main` operation list of any retained `FormalCircuit`
boundary. This is the witnessed-output companion to
`constraintsHold_generalSubcircuit_of_mem`. -/
theorem constraintsHold_formalSubcircuit_of_mem {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (env : Environment F) (ops : Operations F)
    (circuit : FormalCircuit F Input Output)
    (input : Var Input F) (offset : ℕ)
    (subMem : ⟨offset, circuit.toSubcircuit offset input⟩ ∈ ops.subcircuits)
    (constraints : ops.ConstraintsHold env) :
    ((circuit.main input).operations offset).ConstraintsHold env := by
  have nested := constraintsHoldFlat_subcircuit_of_mem env ops
    (circuit.toSubcircuit offset input) subMem constraints
  rwa [FormalCircuit.toSubcircuit, Operations.toNested_toFlat,
    Circuit.constraintsHold_toFlat_iff] at nested

/-- Parent constraints restrict to the `main` operation list of any retained
`FormalAssertion` boundary. This is the assertion-only companion to
`constraintsHold_generalSubcircuit_of_mem`. -/
theorem constraintsHold_assertionSubcircuit_of_mem {Input : TypeMap}
    [ProvableType Input]
    (env : Environment F) (ops : Operations F)
    (circuit : FormalAssertion F Input)
    (input : Var Input F) (offset : ℕ)
    (subMem : ⟨offset, circuit.toSubcircuit offset input⟩ ∈ ops.subcircuits)
    (constraints : ops.ConstraintsHold env) :
    ((circuit.main input).operations offset).ConstraintsHold env := by
  have nested := constraintsHoldFlat_subcircuit_of_mem env ops
    (circuit.toSubcircuit offset input) subMem constraints
  rwa [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Circuit.constraintsHold_toFlat_iff] at nested

end Clean.Operations

/-- Exposing two lists of channels requires the exact interaction list for each exposure. -/
theorem Clean.Operations.exposedChannelsLawful_append (ops : Operations F) (xs ys : List (ExposedChannel F)) :
    ops.ExposedChannelsLawful (xs ++ ys) ↔ ops.ExposedChannelsLawful xs ∧ ops.ExposedChannelsLawful ys := by
  simp only [Operations.ExposedChannelsLawful, List.forall_mem_append]

/-- Flattening discards a general subcircuit's proof-bearing wrapper. -/
theorem Clean.GeneralFormalCircuit.toSubcircuit_toFlat
    (circuit : GeneralFormalCircuit F Input Output) (input : Var Input F) (offset : ℕ) :
    (circuit.toSubcircuit offset input).ops.toFlat = (circuit.main input |>.operations offset).toFlat := by
  simp only [GeneralFormalCircuit.toSubcircuit, GeneralFormalCircuit.toWithHint,
    GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat]

/-- The same flattening equation for a formal assertion, without unfolding its proof fields. -/
theorem Clean.FormalAssertion.toSubcircuit_toFlat
    (circuit : FormalAssertion F Input) (input : Var Input F) (offset : ℕ) :
    (circuit.toSubcircuit offset input).ops.toFlat = (circuit.main input |>.operations offset).toFlat := by
  simp only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat]

/-- Flattening a formal circuit retains the complete original operation list. -/
theorem Clean.FormalCircuit.toSubcircuit_toFlat
    (circuit : FormalCircuit F Input Output) (input : Var Input F) (offset : ℕ) :
    (circuit.toSubcircuit offset input).ops.toFlat = (circuit.main input |>.operations offset).toFlat := by
  simp only [FormalCircuit.toSubcircuit, Operations.toNested_toFlat]

/-- Fixed lookups survive a formal-circuit boundary without inspecting its proof fields. -/
@[circuit_norm] theorem Clean.FormalCircuit.toSubcircuit_lookups
    (circuit : FormalCircuit F Input Output) (input : Var Input F) (offset : ℕ) :
    FlatOperation.lookups (circuit.toSubcircuit offset input).ops.toFlat =
      (circuit.main input |>.operations offset |>.lookups) := by
  rw [FormalCircuit.toSubcircuit_toFlat, Operations.lookups_toFlat]

/-- Fixed lookups survive a formal assertion's subcircuit wrapper. -/
@[circuit_norm] theorem Clean.FormalAssertion.toSubcircuit_lookups
    (circuit : FormalAssertion F Input) (input : Var Input F) (offset : ℕ) :
    FlatOperation.lookups (circuit.toSubcircuit offset input).ops.toFlat =
      (circuit.main input |>.operations offset |>.lookups) := by
  rw [FormalAssertion.toSubcircuit_toFlat, Operations.lookups_toFlat]

section WithHint

variable {HintInput HintOutput : TypeMap} [CircuitType HintInput] [CircuitType HintOutput]

/-- A hint-bearing subcircuit has the same flattened operations as its underlying main circuit. -/
theorem Clean.GeneralFormalCircuit.WithHint.toSubcircuit_toFlat
    (circuit : GeneralFormalCircuit.WithHint F HintInput HintOutput)
    (input : Var HintInput F) (offset : ℕ) :
    (circuit.toSubcircuit offset input).ops.toFlat = (circuit.main input |>.operations offset).toFlat := by
  simp only [GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat]

/-- Hint-bearing wrappers preserve every fixed lookup occurrence and its original table. -/
theorem Clean.GeneralFormalCircuit.WithHint.toSubcircuit_lookups
    (circuit : GeneralFormalCircuit.WithHint F HintInput HintOutput)
    (input : Var HintInput F) (offset : ℕ) :
    FlatOperation.lookups (circuit.toSubcircuit offset input).ops.toFlat =
      (circuit.main input |>.operations offset |>.lookups) := by
  rw [GeneralFormalCircuit.WithHint.toSubcircuit_toFlat, Operations.lookups_toFlat]

end WithHint

@[circuit_norm] theorem Clean.GeneralFormalCircuit.toSubcircuit_constraints
    (circuit : GeneralFormalCircuit F Input Output) (input : Var Input F) (offset : ℕ) :
    FlatOperation.constraints (circuit.toSubcircuit offset input).ops.toFlat =
      (circuit.main input |>.operations offset |>.constraints) := by
  simp only [GeneralFormalCircuit.toSubcircuit, GeneralFormalCircuit.toWithHint,
    GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat]

@[circuit_norm] theorem Clean.GeneralFormalCircuit.toSubcircuit_lookups
    (circuit : GeneralFormalCircuit F Input Output) (input : Var Input F) (offset : ℕ) :
    FlatOperation.lookups (circuit.toSubcircuit offset input).ops.toFlat =
      (circuit.main input |>.operations offset |>.lookups) := by
  simp only [GeneralFormalCircuit.toSubcircuit, GeneralFormalCircuit.toWithHint,
    GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat,
    Operations.lookups_toFlat]

/-- Assertions survive a formal-circuit boundary without inspecting its proof fields. -/
@[circuit_norm] theorem Clean.FormalCircuit.toSubcircuit_constraints
    (circuit : FormalCircuit F Input Output) (input : Var Input F) (offset : ℕ) :
    FlatOperation.constraints (circuit.toSubcircuit offset input).ops.toFlat =
      (circuit.main input |>.operations offset |>.constraints) := by
  rw [FormalCircuit.toSubcircuit_toFlat, Operations.constraints_toFlat]

/-- A formal assertion contributes the assertion list of its underlying circuit. -/
@[circuit_norm] theorem Clean.FormalAssertion.toSubcircuit_constraints
    (circuit : FormalAssertion F Input) (input : Var Input F) (offset : ℕ) :
    FlatOperation.constraints (circuit.toSubcircuit offset input).ops.toFlat =
      (circuit.main input |>.operations offset |>.constraints) := by
  rw [FormalAssertion.toSubcircuit_toFlat, Operations.constraints_toFlat]

@[circuit_norm] theorem Clean.Operations.constraints_flatten
    {F : Type} [FiniteField F] (opss : List (Operations F)) :
    Operations.constraints opss.flatten = (opss.map Operations.constraints).flatten := by
  induction opss with
  | nil => rfl
  | cons ops opss ih =>
      simp only [List.flatten_cons, Operations.constraints_append, List.map_cons,
        List.flatten_cons, ih]

@[circuit_norm] theorem Clean.Operations.lookups_flatten
    {F : Type} [FiniteField F] (opss : List (Operations F)) :
    Operations.lookups opss.flatten = (opss.map Operations.lookups).flatten := by
  induction opss with
  | nil => rfl
  | cons ops opss ih =>
      simp only [List.flatten_cons, Operations.lookups_append, List.map_cons,
        List.flatten_cons, ih]

/-- A fixed loop concatenates the original arithmetic constraints in iteration order. -/
@[circuit_norm] theorem Clean.Circuit.mapFinRange_constraints
    {F : Type} [FiniteField F] {β : Type} {m : ℕ} [NeZero m]
    (body : Fin m → Circuit F β) (constant : Circuit.ConstantLength body) (offset : ℕ) :
    ((Circuit.mapFinRange m body constant).operations offset).constraints =
      (List.ofFn fun (i : Fin m) =>
        ((body i).operations (offset + i * (body 0).localLength)).constraints).flatten := by
  rw [Circuit.mapFinRange.operations_eq, Operations.constraints_flatten, List.map_ofFn]
  rfl

/-- Mapping a fixed range preserves each iteration's lookup occurrences. -/
@[circuit_norm] theorem Clean.Circuit.mapFinRange_lookups
    {F : Type} [FiniteField F] {β : Type} {m : ℕ} [NeZero m]
    (body : Fin m → Circuit F β) (constant : Circuit.ConstantLength body) (offset : ℕ) :
    ((Circuit.mapFinRange m body constant).operations offset).lookups =
      (List.ofFn fun (i : Fin m) =>
        ((body i).operations (offset + i * (body 0).localLength)).lookups).flatten := by
  rw [Circuit.mapFinRange.operations_eq, Operations.lookups_flatten, List.map_ofFn]
  rfl

@[circuit_norm] theorem Clean.Circuit.forEach_constraints
    {F : Type} [FiniteField F] {α : Type} {m : ℕ} [Inhabited α]
    (xs : Vector α m) (body : α → Circuit F Unit) (constant : Circuit.ConstantLength body)
    (offset : ℕ) :
    ((Circuit.forEach xs body constant).operations offset).constraints =
      (List.ofFn fun (i : Fin m) =>
        ((body xs[i]).operations
          (offset + i * (body default).localLength)).constraints).flatten := by
  rw [Circuit.forEach.operations_eq, Operations.constraints_flatten, List.map_ofFn]
  rfl

@[circuit_norm] theorem Clean.Circuit.forEach_lookups
    {F : Type} [FiniteField F] {α : Type} {m : ℕ} [Inhabited α]
    (xs : Vector α m) (body : α → Circuit F Unit) (constant : Circuit.ConstantLength body)
    (offset : ℕ) :
    ((Circuit.forEach xs body constant).operations offset).lookups =
      (List.ofFn fun (i : Fin m) =>
        ((body xs[i]).operations
          (offset + i * (body default).localLength)).lookups).flatten := by
  rw [Circuit.forEach.operations_eq, Operations.lookups_flatten, List.map_ofFn]
  rfl
