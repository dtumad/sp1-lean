module

public import CleanArkLib.LocalAssertions
import ToClean.Gadgets.ReadLookups
public import SP1Clean.Export.BootRamTarget
-- Locality is a claim about the private gate bodies. Keep these imports inside this proof module.
import all ToClean.Gadgets.TablePadding
import all SP1Clean.Export.PrivateRamWindow
import all SP1Clean.Export.BootRamBytes
import all SP1Clean.Export.BootRamPartition

/-! # Polynomial checks for RAM interval openings

The byte windows and the padded interval partition use independent local
witnesses. The same field inputs feed the signed endpoint ledger, including
all zero weights and both occurrences of every repeated endpoint.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.RamGates
open Circuit Semantics CleanArkLib.TableSystem

private theorem window_local :
    Gates.LocalAssertion (PrivateRamByte.windowCircuit (p := SP1Prime)) := by
  unfold PrivateRamByte.windowCircuit
  apply Gates.LocalAssertion.conjunction
  · apply Gates.LocalAssertion.contramap
    refine Gates.LocalAssertion.of_channels _ rfl ?_
    intro x k
    rcases x with ⟨a, b⟩
    simp [Gadgets.Equality.main, circuit_norm]
  · apply Gates.LocalAssertion.all
    rw [List.forall_mem_ofFn_iff]
    intro i
    apply Gates.LocalAssertion.contramap
    refine Gates.LocalAssertion.of_channels _ rfl ?_
    intro x k
    -- Expose just the private address step's main circuit.
    conv => lhs; arg 1; arg 1; fun; whnf
    simp [WordRangeCheck.circuit, MemoryRank.circuit, MemoryRank.lookups,
      Gadgets.Equality.main, circuit_norm]

private theorem byte_row_local : Gates.LocalAssertion BootRamBytes.rowCircuit := by
  unfold BootRamBytes.rowCircuit
  refine Gates.LocalAssertion.conjunction (window_local.contramap _ _ _)
    (Gates.LocalAssertion.conjunction ?_ ?_)
  all_goals
    apply Gates.LocalAssertion.contramap
    refine Gates.LocalAssertion.of_channels _ rfl ?_
    intro x k
    -- Before and after use the same private byte decomposition.
    conv => lhs; arg 1; arg 1; fun; whnf
    simp [Gadgets.ToBits.rangeCheck, Gadgets.ToBits.toBits, Gadgets.Equality.main, circuit_norm]

/-- The edit windows use only local equations at any public capacity. -/
theorem bytes_local (n : Nat) : Gates.Local (BootRamBytes.circuit n) := by
  unfold BootRamBytes.circuit
  apply Gates.LocalAssertion.toLocal
  apply Gates.LocalAssertion.all
  rw [List.forall_mem_ofFn_iff]
  exact fun _ => byte_row_local.contramap _ _ _

private theorem prefix_local (m : Nat) :
    Gates.LocalAssertion (Gadgets.PrefixMask.circuit (F := SP1Field) m) := by
  refine Gates.LocalAssertion.of_channels _ rfl ?_
  intro x k
  simp [Gadgets.PrefixMask.circuit, circuit_norm]

/-- Both prefix checks and the power-of-two padding sentinel are local. -/
theorem padding_local (m : Nat) :
    Gates.LocalAssertion (Gadgets.TablePadding.circuit (F := SP1Field) m) := by
  unfold Gadgets.TablePadding.circuit
  refine Gates.LocalAssertion.conjunction ((prefix_local m).contramap _ _ _)
    (Gates.LocalAssertion.all _ ?_)
  rw [List.forall_mem_ofFn_iff]
  exact fun _ _ _ => ⟨rfl, rfl⟩

private theorem interval_local : Gates.LocalAssertion BootRamShape.row := by
  refine Gates.LocalAssertion.of_channels _ rfl ?_
  intro x k
  simp [BootRamShape.row, WordRangeCheck.circuit, WordOrder.circuit, Gadgets.IsEqual.circuit,
    Gadgets.IsEqual.main_lookups, Gadgets.ToBits.rangeCheck, Gadgets.ToBits.toBits, circuit_norm]

private theorem link_local : Gates.LocalAssertion BootRamShape.link := by
  refine Gates.LocalAssertion.of_channels _ rfl ?_
  intro x k
  simp [BootRamShape.link, Gadgets.IsEqual.circuit, Gadgets.IsEqual.main_lookups,
    Gadgets.IsZeroField.circuit, Gadgets.Equality.main, circuit_norm]

/-- Includes the links at both boundaries, even for an empty bank. -/
theorem shape_local (m : Nat) : Gates.Local (BootRamShape.circuit m) := by
  unfold BootRamShape.circuit
  apply Gates.LocalAssertion.toLocal
  refine Gates.LocalAssertion.conjunction ((padding_local m).contramap _ _ _)
    (Gates.LocalAssertion.conjunction (Gates.LocalAssertion.all _ ?_) (Gates.LocalAssertion.all _ ?_))
  · rw [List.forall_mem_ofFn_iff]
    exact fun _ => interval_local.contramap _ _ _
  · rw [List.forall_mem_ofFn_iff]
    exact fun _ => link_local.contramap _ _ _

variable {n m : Nat}

/-- Only the source image and the two capacities determine the installation. -/
@[expose] def Valid (s : MemorySnapshot) (edits : BootRamBytes.Input n SP1Field) (bank : BootRamShape.Input m SP1Field) : Prop :=
  (∃ aux, Gates.Holds (BootRamBytes.circuit n) edits aux) ∧
  (∃ aux, Gates.Holds (BootRamShape.circuit m) bank aux) ∧
  LogUpBalanced (BootRamEdges.ledger false
    ((s.memory.intervals (2^48)).map MemoryInterval.encode ++ BootRamBytes.rows edits) ++
    BootRamEdges.ledger true (bank.2.toList.map Prod.snd))

/-- Neither the edits nor the target rows need to be authenticated in advance. -/
theorem valid_iff (s : MemorySnapshot) (edits : BootRamBytes.Input n SP1Field) (bank : BootRamShape.Input m SP1Field) :
    Valid s edits bank ↔ BootRamTarget.Valid s edits bank := by
  rw [Valid, Gates.exists_iff _ (bytes_local n) edits (BootRamBytes.assumptions edits),
    Gates.exists_iff _ (shape_local m) bank (BootRamShape.assumptions bank)]
  rfl

end SP1Clean.Export.BootTables.RamGates
