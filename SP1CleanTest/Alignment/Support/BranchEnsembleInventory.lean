module

public import SP1CleanTest.Alignment.Support.BranchEnsembleFixture

/-! # Authenticated finite checking of the complete branch host assembly -/

public section

open Clean

namespace SP1Clean.Audit.BranchEnsemble

open SP1CleanTest.Alignment.InstalledAssembly
open SP1Clean.Export.InstalledAssembly
open Circuit Air.Flat SP1Clean.Semantics

/-- Check actual physical rows and every registered channel, including their capacity bound. -/
@[expose] def checkPhysical (target : ExecutionSnapshot) (input : SP1PublicIO SP1Field) (seeds : List Seed)
    (bounded : seeds.length ≤ UInt64.size) : Bool :=
  (description (context target)).checkWitness (witness target input seeds bounded)

/-- The Boolean checker proves the raw predicates on the original full host assembly. -/
theorem checkPhysical_iff (target : ExecutionSnapshot) (input : SP1PublicIO SP1Field) (seeds : List Seed)
    (bounded : seeds.length ≤ UInt64.size) :
    checkPhysical target input seeds bounded = true ↔
      (assembly (context target)).interactionsFit .logUp (witness target input seeds bounded).heights ∧
      (witness target input seeds bounded).Constraints ∧ (witness target input seeds bounded).Balanced .logUp :=
  EnsembleCheck.checkWitness_iff _ _

/-- Reject malformed seeds before construction, then check the original complete physical witness. -/
@[expose] def check (target : ExecutionSnapshot) (input : SP1PublicIO SP1Field) (consumers : List Seed) : Bool :=
  match seeds? target input consumers with
  | none => false
  | some seeds => if bounded : seeds.length ≤ UInt64.size then
      checkPhysical target input seeds bounded else false

end SP1Clean.Audit.BranchEnsemble
