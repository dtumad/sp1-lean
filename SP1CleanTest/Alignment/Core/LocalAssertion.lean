module

public import Clean.Circuit

/-! # Exercise a local Clean assertion with its generated witnesses -/

public section

open Clean

namespace SP1CleanTest.Core
open Circuit

/-- Refuse any nonlocal operation, including a hidden lookup or interaction. -/
@[expose] def checkLocal {F : Type} [FiniteField F] {I : TypeMap} [ProvableType I]
    (a : FormalAssertion F I) (x : I F) : Bool :=
  let program := a.main (varFromOffset I 0)
  let env := (program.proverEnvironment (.empty _) (ProverHint.empty F) (toElements x).toList).toEnvironment
  (program.operations (size I)).toFlat.all fun op =>
    match op with
    | .witness .. => true
    | .assert e => env e == 0
    | _ => false

end SP1CleanTest.Core
