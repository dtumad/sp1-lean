/-
Authors: Devon Tuma
-/
module

public import BootTables.Registers
public import BootTables.ProviderInput
public import ToClean.Air.ProviderRead

/-! # Checking the opened target register rows

Read the four word limbs and the arbitrary signed count, then re-encode each
row to verify the public index, width and eligibility. An unreadable row gets
a zero candidate and fails the exact comparison.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Registers
open Air.Flat Circuit Semantics FormalModel FinalMemoryChange CleanArkLib.TableSystem
attribute [local instance 2000] FiniteField.instDecidableEq

variable {n m : Nat}

private def extract (rows : List (Array SP1Field)) : PrivateRegisterProvider.Rows SP1Field :=
  Vector.ofFn fun i =>
    let row := TableSlots.readRow (ProvablePair (StaticTable.Entry RegisterSnapshotRow) field) rows[i.val]?
    (row.1.payload.value, row.2)

private theorem extract_cells (rs : PrivateRegisterProvider.Rows SP1Field) :
    extract (PrivateRegisterProvider.cells rs) = rs := by
  apply Vector.ext
  intro i hi
  simp only [extract, PrivateRegisterProvider.cells, Vector.getElem_ofFn, List.getElem?_ofFn,
    hi, ↓reduceDIte, TableSlots.readRow_encode]

/-- All comparisons involve the first 32 rows and the shared edit words. -/
def check (s : MemorySnapshot) (words : Opening n SP1Field) (p : ProviderInput m) : Bool :=
  let rows := p.rows.take 32
  let rs := extract rows
  decide (32 ≤ m) && decide (p.mask.toList = pattern m) &&
    Gates.check (PrivateRegisterProvider.circuit s n) (words, rs) &&
    decide (rows = PrivateRegisterProvider.cells rs)

private theorem check_iff (s : MemorySnapshot) (words : Opening n SP1Field) (p : ProviderInput m) :
    check s words p = true ↔
      32 ≤ m ∧ p.mask.toList = pattern m ∧
        ∃ rs : PrivateRegisterProvider.Rows SP1Field,
          (∃ aux, Gates.Holds (PrivateRegisterProvider.circuit s n) (words, rs) aux) ∧
          p.rows.take 32 = PrivateRegisterProvider.cells rs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    Gates.check_iff _ (RegisterGates.circuit_local s n) _ (PrivateRegisterProvider.assumptions ..)]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ok, rows⟩
    exact ⟨_, (Gates.exists_iff _ (RegisterGates.circuit_local s n) _
      (PrivateRegisterProvider.assumptions ..)).mpr ok, rows⟩
  · rintro ⟨rs, gates, rows⟩
    rw [rows, extract_cells]
    exact ⟨(Gates.exists_iff _ (RegisterGates.circuit_local s n) _
      (PrivateRegisterProvider.assumptions ..)).mp gates, rfl⟩

theorem installed_iff (c : BootClaim) (caps : Vector Nat 130) (words : Opening n SP1Field)
    (cells : Array SP1Field) :
    Installed c caps words cells ↔
      check c.image.memorySnapshot words (providerInput c caps position (by decide) cells) = true := by
  rw [Installed, publicProvider_iff c caps position (by decide)]
  exact (check_iff ..).symm

end SP1Clean.Export.BootTables.Registers
