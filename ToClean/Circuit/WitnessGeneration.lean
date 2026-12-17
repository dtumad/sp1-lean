module

public import Clean.Circuit.WitnessGeneration

/-! # Size and prefix of generated witnesses

These lemmas transfer Clean's list-based size and prefix guarantees to the array
returned by circuit witness generation.
-/

@[expose] public section

variable {F : Type} [FiniteField F] {α : Type}

namespace Clean.Circuit

/-- Witness generation extends `init`: it appends exactly the circuit's local witnesses. -/
theorem size_witgen (circuit : Circuit F α) (data : ProverData F) (hint : ProverHint F)
    (init : Array F) :
    (circuit.witgen data hint init).size
      = init.size + (circuit.operations init.size).localLength := by
  rw [witgen, FlatOperation.witgen_eq_dynamicWitnesses]
  simp only [List.size_toArray, FlatOperation.dynamicWitnesses_length,
    Array.length_toList, FlatOperation.localLength_toFlat]

/-- Witness generation leaves `init` in place: the generated row starts with the cells it was
seeded with. -/
theorem getElem?_witgen_of_lt (circuit : Circuit F α) (data : ProverData F)
    (hint : ProverHint F) {init : Array F} {i : ℕ} (hi : i < init.size) :
    (circuit.witgen data hint init)[i]?.getD 0 = init[i] := by
  rw [witgen, FlatOperation.witgen_eq_dynamicWitnesses]
  rw [List.getElem?_toArray]
  exact FlatOperation.getElem?_dynamicWitnesses_of_lt (by simpa using hi)

end Clean.Circuit
