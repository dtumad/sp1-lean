module

public import Clean.Backends.Circom.R1CS

/-! # Public and private input counts for Clean's R1CS JSON export

The pinned compiler places all caller inputs after the outputs in their original order.
A verifier can publish a prefix and use the remaining input wires as witnesses. The
two standard visibility counts are the only header fields that depend on this choice.
-/

@[expose] public section

namespace Backends.Circom
open Lean

/-- Compile with the upstream signal numbering and expose only the chosen input prefix.
Witness generation uses the original total input count and signal names. -/
def compileR1CSWithPrivateInputs {F : Type} [FiniteField F] (fieldPrime publicInputs privateInputs : Nat)
    (inputNames : List String) (outputVarIdx : List Nat) (ops : List (Operation F)) (numWords : Nat) :
    Except String String := do
  let encoded ← compileR1CS fieldPrime (publicInputs + privateInputs) inputNames outputVarIdx ops numWords
  let obj ← (← Json.parse encoded).getObj?
  return (Json.obj ((obj.insert "nPubInputs" (toJson publicInputs)).insert "nPrvInputs" (toJson privateInputs))).pretty

end Backends.Circom
