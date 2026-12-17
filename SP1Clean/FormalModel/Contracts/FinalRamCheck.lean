module

public import SP1Clean.FormalModel.Contracts.FinalMemoryChange
public import SP1Clean.FormalModel.Contracts.FinalRamValue

/-! # A validated final RAM value and its optional change contribution -/

public section

open Clean

namespace SP1Clean.FinalRamCheck

open Circuit Semantics

/-- The existing complete target read and its coverage selector. -/
structure Inputs (F : Type) where
  /-- Complete final RAM record, including its clock and value. -/
  record : Channels.MemoryMsg F
  /-- Boolean contribution to the complete change inventory. -/
  selected : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- The complete physical row adds Boolean activity to the semantic check input. -/
abbrev RowInput := ProvablePair Inputs field

/-- The entire target RAM word agrees, with a Boolean coverage contribution. -/
@[expose] def Spec {p : ℕ} [Fact p.Prime] (target : MemorySnapshot) (input : Inputs (ZMod p)) : Prop :=
  FinalRamValue.Spec target input.record ∧
    FinalMemoryChange.Spec ⟨input.record, input.selected⟩

end SP1Clean.FinalRamCheck
