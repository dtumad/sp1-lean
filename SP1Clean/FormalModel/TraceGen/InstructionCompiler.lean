module

public import Clean.Circuit.Expression

/-! # Typed inputs and honest-prover contracts for an installed instruction family -/

@[expose] public section

open Clean

namespace SP1Clean.TraceGen

/-- One family's event encoding and inactive input, both valid under arbitrary prover data. -/
structure InstructionCompiler {F Event Input : Type} (valid : Event → Prop)
    (assumes : Input → ProverData F → ProverHint F → Prop) where
  /-- Encode the physical input row of an active event. -/
  active : Event → Input
  /-- Inactive input replicated to fill the demand table. -/
  padding : Input
  active_valid : ∀ event, valid event → ∀ data hint, assumes (active event) data hint
  padding_valid : ∀ data hint, assumes padding data hint

namespace InstructionCompiler

variable {F Event Input : Type} {valid : Event → Prop}
  {assumes : Input → ProverData F → ProverHint F → Prop}
  (compiler : InstructionCompiler valid assumes)

/-- One row per event in the original order, including repeated events. -/
def activeInputs (events : List Event) : List Input :=
  events.map compiler.active

/-- The caller chooses the height policy. Only a suffix consists of padding rows. -/
def inputs (events : List Event) (padding : ℕ) : List Input :=
  compiler.activeInputs events ++ List.replicate padding compiler.padding

@[simp] theorem activeInputs_length (events : List Event) :
    (compiler.activeInputs events).length = events.length :=
  List.length_map ..

@[simp] theorem inputs_length (events : List Event) (padding : ℕ) :
    (compiler.inputs events padding).length = events.length + padding := by
  simp only [inputs, List.length_append, activeInputs_length, List.length_replicate]

theorem activeInputs_valid {events : List Event} (h : ∀ e ∈ events, valid e)
    (data : ProverData F) (hint : ProverHint F) :
    ∀ input ∈ compiler.activeInputs events, assumes input data hint := by
  intro input member
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
  exact compiler.active_valid e (h e he) data hint

/-- Discharge the row premise of Clean's table builder for any committed data and prover hint. -/
theorem inputs_valid {events : List Event} {padding : ℕ} (h : ∀ e ∈ events, valid e)
    (data : ProverData F) (hint : ProverHint F) :
    ∀ input ∈ compiler.inputs events padding, assumes input data hint := by
  intro input member
  rcases List.mem_append.mp member with active | pad
  · exact compiler.activeInputs_valid h data hint input active
  · rw [List.eq_of_mem_replicate pad]
    exact compiler.padding_valid data hint

end InstructionCompiler

end SP1Clean.TraceGen
