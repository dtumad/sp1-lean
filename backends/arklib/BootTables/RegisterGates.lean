import CleanArkLib.LocalAssertions
import SP1Clean.Export.PrivateRegisterProvider
import SP1Clean.Math.SP1Field
import ToClean.Gadgets.ReadLookups

/-! # Polynomial checks for the final register bank

Each register uses the same edit vector and its own public fallback word.
Only the local arithmetic witnesses are new. The counts, including zero
counts, remain in the seven physical fields read by the channel ledger.
-/

namespace SP1Clean.Export.BootTables.RegisterGates
open Circuit Gadgets Semantics FinalMemoryChange CleanArkLib.TableSystem

private abbrev Fp := ZMod SP1Prime

private theorem read_local (n : Nat) : Gates.LocalAssertion (AssocRead.check (F := Fp) ReadKey 4 n) := by
  refine Gates.LocalAssertion.of_channels _ rfl ?_
  intro x offset
  simp [AssocRead.check, AssocRead.circuit, AssocRead.main_lookups, circuit_norm]

/-- All 32 reads and word range checks use only local equations. -/
theorem circuit_local (s : MemorySnapshot) (n : Nat) :
    Gates.Local (PrivateRegisterProvider.circuit (p := SP1Prime) s n) := by
  apply Gates.LocalAssertion.toLocal
  unfold PrivateRegisterProvider.circuit
  apply Gates.LocalAssertion.all
  rw [List.forall_mem_ofFn_iff]
  intro i
  unfold PrivateRegisterProvider.rowCircuit
  apply Gates.LocalAssertion.conjunction
  · apply Gates.LocalAssertion.contramap
    exact read_local n
  · apply Gates.LocalAssertion.contramap
    exact Gates.LocalAssertion.of_channels WordRangeCheck.circuit rfl WordRangeCheck.main_lookups

end SP1Clean.Export.BootTables.RegisterGates
