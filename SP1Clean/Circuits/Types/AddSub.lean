module

public import Clean.Circuit.Provable
public import ToClean.Circuit.StructEvalLemmas
public import SP1Clean.Math.Word
public import SP1Clean.Circuits.Types.U16MSBOperation

/-! # Addition and subtraction columns

Full-width operations store four result limbs. The word variants store two limbs
and the witness for the sign bit used to extend the result.
-/

@[expose] public section

namespace SP1Clean.Circuits.Types

/-- Circuit columns for `AddOperation`. -/
structure AddOperation (F : Type) where
  /-- Low 64 bits of the sum, in four 16-bit limbs. -/
  value : (Word F)
deriving ProvableStruct
provable_struct_eval_lemmas AddOperation

end SP1Clean.Circuits.Types

namespace SP1Clean.SubOperation

/-- The low 64 bits of the difference. -/
structure Columns (F : Type) where
  /-- The result as four 16-bit limbs. -/
  value : Word F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

end SP1Clean.SubOperation

namespace SP1Clean.AddwOperation

/-- The ADDW result and sign witness. -/
structure Columns (F : Type) where
  /-- The two low limbs before sign extension. -/
  value : Vector F 2
  /-- Witness for the high bit of the second limb. -/
  msb : Circuits.Types.U16MSBOperation F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

end SP1Clean.AddwOperation

namespace SP1Clean.SubwOperation

/-- The SUBW result and sign witness. -/
structure Columns (F : Type) where
  /-- The two low limbs before sign extension. -/
  value : Vector F 2
  /-- Witness for the high bit of the second limb. -/
  msb : Circuits.Types.U16MSBOperation F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

end SP1Clean.SubwOperation
