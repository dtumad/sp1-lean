module

public import CleanArkLib.LocalAssertions
import ToClean.Gadgets.ReadLookups
public import SP1Clean.Export.BootChangeCheck

/-! # Polynomial checks for the shared memory edits

Each original slot borrows an interval from the public source bank. A second
copy is ordered to check uniqueness. The local equations use one auxiliary
vector and both exact ledgers read the same edits, intervals and sorted copy.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.EditGates
open Air.Flat Circuit Semantics CleanArkLib.TableSystem

private theorem row_local : Gates.LocalAssertion BootChangeRows.row := by
  refine Gates.LocalAssertion.of_channels _ rfl ?_
  intro x n
  simp [BootChangeRows.row, WordRangeCheck.circuit, WordOrder.circuit, Gadgets.IsEqual.circuit,
    Gadgets.IsEqual.main_lookups, Gadgets.ToBits.rangeCheck, Gadgets.ToBits.toBits, circuit_norm]

private theorem pair_local : Gates.LocalAssertion BootChangeOrder.pair := by
  refine Gates.LocalAssertion.of_channels _ rfl ?_
  intro x n
  simp [BootChangeOrder.pair, WordRangeCheck.circuit, WordOrder.circuit,
    Gadgets.IsEqual.circuit, Gadgets.IsEqual.main_lookups, circuit_norm]

/-- The assertion can be checked locally at every capacity, including zero. -/
theorem circuit_local (n : Nat) : Gates.Local (BootChangeCheck.circuit n) := by
  unfold BootChangeCheck.circuit
  apply Gates.LocalAssertion.toLocal
  apply Gates.LocalAssertion.conjunction
  · apply Gates.LocalAssertion.contramap
    unfold BootChangeRows.circuit
    apply Gates.LocalAssertion.all
    rw [List.forall_mem_ofFn_iff]
    exact fun _ => row_local.contramap _ _ _
  · apply Gates.LocalAssertion.contramap
    unfold BootChangeOrder.circuit
    apply Gates.LocalAssertion.all
    rw [List.forall_mem_ofFn_iff]
    exact fun _ => pair_local.contramap _ _ _

variable {n : Nat}

/-- Only the local gate witnesses are hidden. The public occurrence guard,
weighted source reads and unit-weight permutation are checked separately. -/
@[expose] def Valid (s : MemorySnapshot) (x : BootChangeCheck.Input n SP1Field) (counts : BootChangeCheck.Counts s SP1Field) :
    Prop :=
  n < SP1Prime ∧ (∃ aux, Gates.Holds (BootChangeCheck.circuit n) x aux) ∧
    LogUpBalanced (BootChangeSource.ledger s counts (BootChangeRows.queries x.1)) ∧
    LogUpBalanced (BootChangeOrder.ledger x.1.1 x.2)

/-- Exact for arbitrary submitted rows, intervals, weights and sorted copies. -/
theorem valid_iff (s : MemorySnapshot) (x : BootChangeCheck.Input n SP1Field) (counts : BootChangeCheck.Counts s SP1Field) :
    Valid s x counts ↔ BootChangeCheck.Valid s x counts := by
  rw [Valid, BootChangeCheck.Valid, Gates.exists_iff _ (circuit_local n) x (BootChangeCheck.assumptions x)]

end SP1Clean.Export.BootTables.EditGates
