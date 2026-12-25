module

public import CleanArkLib.Gates
public import SP1Clean.Export.BootEditWitness

/-! # Boot controls as local polynomial equations

The register test reads the original edits. The queue, stream and Sail checks
read the original advice. Both layouts and every equation are independent of
the values of those inputs.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables

open Circuit CleanArkLib.TableSystem BootExecution FormalModel Gadgets

private theorem advice_local (cap : AdviceCapacity) (replies : Nat) : Gates.Local (Advice.circuit cap replies) := by
  simp [Gates.Local, Gates.ops, Advice.circuit, ByteChunks.circuit, ByteBuffer.circuit,
    PrefixMask.circuit, WordRangeCheck.circuit, WordRangeCheck.main,
    ToBits.rangeCheck, ToBits.toBits, FormalAssertion.toSubcircuit_interactions,
    GeneralFormalCircuit.toSubcircuit_interactions, ToBits.main, Equality.circuit, Equality.main, circuit_norm]

/-- Only the local suffixes of the two assertions are existentially quantified.
There is one zero-register check per public edit slot, including vacant slots. -/
@[expose] def Controls {c : BootClaim} {layout : Layout} (w : EditWitness c layout) : Prop :=
  (∀ i : Fin layout.words, ∃ aux, Gates.Holds BootChangeZero.row w.edits[i.val] aux) ∧
  ∃ aux, Gates.Holds (Advice.circuit layout.advice c.publicInputs.replies.length) w.advice aux

theorem controls_iff {c : BootClaim} {layout : Layout} (w : EditWitness c layout) :
    Controls w ↔ w.Controls := by
  rw [Controls, EditWitness.Controls, BootChangeZero.circuit_spec]
  refine and_congr (forall_congr' fun i => ?_) (Gates.exists_iff _ (advice_local ..) _ trivial)
  exact Gates.exists_iff BootChangeZero.row ⟨rfl, rfl⟩ _ trivial

end SP1Clean.Export.BootTables
