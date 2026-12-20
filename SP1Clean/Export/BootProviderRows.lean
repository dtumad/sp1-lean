module

public import SP1Clean.Export.BootReaderRows
public import ToClean.Air.CertifiedTables

/-! # Local constraints of the five reconstructed boot providers

The structural decoder installs the cells produced by the three hint providers, the
register bank and the RAM bank. Their local constraints survive restoration into the
complete ensemble, whose height and channel checks still inspect those same tables.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootProviderRows
open Circuit Air.Flat Semantics FormalModel Machine BootExecution HostHintQueue.PrivateSource NativeShard.SpatialReads
attribute [local irreducible] Payload.assembly

private def installed (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) : List (Table SP1Field) :=
  [(hintNodeSlot ctx).table w,(hintSourceSlot ctx).table w,(hintSuffixSlot ctx).table w,
    (targetMemorySlot ctx false).table w,(targetMemorySlot ctx true).table w]

/-- Local table checks still required after the two readers and their five providers. -/
def remaining (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) : String → Bool :=
  EnsembleCheck.exceptTables BootReaderRows.remaining (installed ctx w)

/-- Every slot before the first hint provider survives both filters. The ensemble requires
unique table names, so the physical order suffices without inspecting any circuit body. -/
theorem remaining_before_providers (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx))
    {component : Component SP1Field} (slot : TableSlot (Payload.assembly ctx).tables component)
    (early : slot.index.val < (hintNodeSlot ctx).index.val) :
    remaining ctx w (slot.table w).component.circuit.name = true := by
  have distinct {c : Component SP1Field} (other : TableSlot (Payload.assembly ctx).tables c)
      (late : (hintNodeSlot ctx).index.val ≤ other.index.val) :
      (slot.table w).component.circuit.name ≠ (other.table w).component.circuit.name := by
    intro same
    apply ne_of_lt (early.trans_le late)
    apply w.tables_unique_names.eq_of_getElem?_eq
    · rw [List.length_map, ← w.same_length]
      exact slot.index.isLt
    · simp only [List.getElem?_map, slot.table_lookup w, other.table_lookup w, Option.map_some, same]
  rw [remaining, EnsembleCheck.exceptTables, Bool.and_eq_true, BootReaderRows.remaining_iff ctx w,
    Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro ram
    cases ram <;> apply distinct <;> exact of_decide_eq_true rfl
  · intro t member
    rw [beq_iff_eq]
    simp only [installed, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Ne.symm
      apply distinct
      exact of_decide_eq_true rfl

/-- Restoration preserves all five provider certificates at their native slots. The
header, occurrence bounds and selected channel balances retain their original checks. -/
theorem check_iff {n b k : Nat} (c : BootClaim) (h : HintOpening n b k) (ts : Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) {w}
    (made : h.restoredRows? c ts rs ram = some w)
    (ids : ts.Installed (c.publicInputs.hints ++ h.suffix c)) (checks : ts.Checked)
    (ramId : ram.component = (TraceGen.MixedTargetMemory.targetMembers (h.endpoint.snapshot c).sail.memorySnapshot true).component
      (TraceGen.MixedTargetMemory.targetMembers_fit _ true)) (ramChecked : ram.Constraints) (channels : String → Bool) :
    let target := h.endpoint.snapshot c
    let ctx := context c (h.suffix c) target
    checkRowsSelected c (h.suffix c) target w BootReaderRows.remaining channels = true ↔
      checkRowsSelected c (h.suffix c) target w (remaining ctx w) channels = true := by
  intro target ctx
  have copy (a t : Table SP1Field) (member : t ∈ w.tables) (id : t.component = a.component)
      (raw : t.table = a.table) (ok : a.Constraints) : t ∈ w.tables ∧ t.Constraints := by
    have free := Payload.lookupFree ctx _ (EnsembleWitness.component_mem_tables_of_mem member)
    exact ⟨member,Table.constraints_of_same_cells a t id raw (id ▸ free) ok⟩
  have raw := h.restored_hint_cells c ts rs ram made
  have certified : ∀ t ∈ installed ctx w, t ∈ w.tables ∧ t.Constraints := by
    intro t member
    simp only [installed,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact copy ts.nodes _ ((hintNodeSlot ctx).table_mem w) (((hintNodeSlot ctx).table_component w).trans ids.1.symm)
        raw.1 checks.1
    · exact copy ts.words _ ((hintSourceSlot ctx).table_mem w) (((hintSourceSlot ctx).table_component w).trans ids.2.1.symm)
        raw.2.1 checks.2.1
    · exact copy ts.suffixes _ ((hintSuffixSlot ctx).table_mem w) (((hintSuffixSlot ctx).table_component w).trans ids.2.2.symm)
        raw.2.2 checks.2.2
    · exact ⟨(targetMemorySlot ctx false).table_mem w,
        PrivateRegisterProvider.cells_constrained target.sail.memorySnapshot rs _ ((targetMemorySlot ctx false).table_component w)
          (h.restored_register_cells c ts rs ram made).1⟩
    · exact copy ram _ ((targetMemorySlot ctx true).table_mem w) (((targetMemorySlot ctx true).table_component w).trans ramId.symm)
        (h.restored_ram_cells c ts rs ram made).1 ramChecked
  unfold checkRowsSelected
  simp only [Bool.and_eq_true]
  exact and_congr_right fun _ => (Payload.description ctx).checkSelected_exceptTables w _ channels _
    (fun t mem => (certified t mem).1) (fun t mem => (certified t mem).2)

end SP1Clean.Export.BootProviderRows
