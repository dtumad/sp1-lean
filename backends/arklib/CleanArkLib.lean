module

public import CleanArkLib.Sparse
public import Clean.Backends.Circom.Compile

/-! # A direct adapter from Clean to ArkLib's R1CS

Clean's sparse triples and the ArkLib adapter have definitionally equal types.
The standalone sparse module also serves protocol clients that import Batteries'
vector lemmas, whose names overlap Clean's in the pinned releases.
-/

namespace CleanArkLib

/-- Clean's compiler output can be used directly, without converting any row. -/
public theorem sparseRow_eq_constraint (F : Type) : SparseRow F = Backends.Circom.Constraint F := rfl

end CleanArkLib
