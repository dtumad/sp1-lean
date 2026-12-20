/-
Authors: Devon Tuma
-/
module

public import Clean.Circuit.Operations

/-! # Composing Clean's channel requirements

Clean composes the guarantees of consecutive operation lists. For requirements, each list
can use its own shallow constraints to justify its interactions. These lemmas keep the same
declared interface on both sides and let a witness-only prefix stay folded.
Remove them once Clean has the corresponding composition rules for requirements.
-/

public section

namespace Clean.Operations.RequirementsChannelsLawful

variable {F : Type} [FiniteField F] {xs ys : Operations F}
  {guarantees requirements : List (RawChannel F)}

/-- Two blocks checked against a common interface can be executed in sequence. -/
theorem append (left : xs.RequirementsChannelsLawful guarantees requirements)
    (right : ys.RequirementsChannelsLawful guarantees requirements) :
    (xs ++ ys).RequirementsChannelsLawful guarantees requirements := by
  refine ⟨?_, ?_, ?_⟩
  · rw [subcircuitChannelsWithRequirements_append]
    exact List.append_subset.mpr ⟨left.1, right.1⟩
  · rw [shallowChannels_append]
    intro ch present
    exact (List.mem_append.mp present).elim (left.2.1 ch) (right.2.1 ch)
  · intro env checks
    rw [ConstraintsHold.Shallow, forAllNoOffset_append] at checks
    rw [InChannelsOrRequirements, forAllNoOffset_append]
    exact ⟨left.2.2 env checks.1, right.2.2 env checks.2⟩

/-- Without direct interactions only the subcircuits' declared requirements matter. -/
theorem of_no_shallow (registered : xs.subcircuitChannelsWithRequirements ⊆ requirements)
    (empty : xs.shallowInteractions = []) :
    xs.RequirementsChannelsLawful guarantees requirements := by
  refine ⟨registered, ?_, ?_⟩
  · simp [shallowChannels_eq_interactions_map, empty]
  · intro env _
    simp [inChannelsOrRequirements_iff_forall_mem, empty]

end Clean.Operations.RequirementsChannelsLawful
