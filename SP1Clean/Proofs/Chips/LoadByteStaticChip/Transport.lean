module

import ToClean.Circuit.SubcircuitProjection
public import SP1Clean.Proofs.Chips.LoadByteStaticChip.Witgen
import SP1Clean.Proofs.Chips.LoadByteStaticChip.FixedTable

/-! # Exact constraint and occurrence transport for the LoadByte replacement -/

public section

open Clean

namespace SP1Clean.LoadByteStaticChip

open Circuit
open LoadByteChip (Inputs)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

local instance : Fact (p > 512) := ⟨by have := Fact.out (p := 2 ^ 17 < p); omega⟩

private theorem perm_insert_three {α : Type} (a b c tail : List α) (x : α) :
    (a ++ (b ++ (c ++ x :: tail))).Perm (x :: (a ++ (b ++ (c ++ tail)))) := by
  simpa only [List.append_assoc] using
    (List.perm_middle (a := x) (l₁ := a ++ b ++ c) (l₂ := tail))

/-- Every original arithmetic assertion, in its original order, is preserved. -/
theorem assertions_eq_original (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).constraints =
      ((LoadByteChip.main input).operations offset).constraints := rfl

/-- The two lookup occurrences use the upstream table, including zero-valued padding requests. -/
theorem lookups_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).lookups =
      [{ table := Gadgets.ByteTable.toRaw,
         entry := #v[(input.is_lb + input.is_lbu) * input.selected_limb_low_byte] },
       { table := Gadgets.ByteTable.toRaw,
         entry := #v[(input.is_lb + input.is_lbu) *
           ((input.selected_limb - input.selected_limb_low_byte) *
             Expression.const ((256 : ZMod p)⁻¹))] }] := by
  have empty := LoadByteChip.main_lookups input offset
  simp only [LoadByteChip.main, circuit_norm, List.append_eq_nil_iff] at empty
  simp only [main, circuit_norm, empty]

private theorem byte_lookup_contains (env : Environment (ZMod p)) (value : Expression (ZMod p)) :
    (Lookup.mk Gadgets.ByteTable.toRaw #v[value]).Contains env ↔ (env value).val < 256 := by
  simp only [Lookup.Contains, Table.toRaw, Vector.map_mk, List.map_toArray,
    List.map_cons, List.map_nil]
  exact fixedByte_contains_iff _ _

/-- Exact raw constraint transport: unchanged assertions plus the two authenticated byte checks. -/
theorem constraints_iff (input : Var Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p)) :
    ((main input).operations offset).ConstraintsHold env ↔
      ((LoadByteChip.main input).operations offset).ConstraintsHold env ∧
      (env ((input.is_lb + input.is_lbu) * input.selected_limb_low_byte)).val < 256 ∧
      (env ((input.is_lb + input.is_lbu) *
        ((input.selected_limb - input.selected_limb_low_byte) *
          Expression.const ((256 : ZMod p)⁻¹)))).val < 256 := by
  simp only [Operations.ConstraintsHold, assertions_eq_original, LoadByteChip.main_lookups, lookups_eq,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    byte_lookup_contains, false_implies, implies_true, and_true]

/-- The alternative preserves all legitimate inactive-row freedom, on arbitrary witness cells. -/
theorem inactive_constraints_iff (input : Var Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p)) (inactive : env (input.is_lb + input.is_lbu) = 0) :
    ((main input).operations offset).ConstraintsHold env ↔
      ((LoadByteChip.main input).operations offset).ConstraintsHold env := by
  rw [constraints_iff]
  have hz (v : Expression (ZMod p)) : env ((input.is_lb + input.is_lbu) * v) = 0 := by
    change env (input.is_lb + input.is_lbu) * env v = 0
    rw [inactive, zero_mul]
  simp only [hz, ZMod.val_zero]
  simp

/-- The original raw assertions force the activity gate to be binary. -/
theorem original_isReal_binary (input : Var Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (holds : ((LoadByteChip.main input).operations offset).ConstraintsHold env) :
    env (input.is_lb + input.is_lbu) = 0 ∨ env (input.is_lb + input.is_lbu) = 1 := by
  have h := holds.1 ((input.is_lb + input.is_lbu) * ((input.is_lb + input.is_lbu) - 1))
    (by simp [LoadByteChip.main, circuit_norm])
  simp only [circuit_norm] at h ⊢
  simpa only [sub_eq_zero] using mul_eq_zero.mp h

/-- All old interaction occurrences remain, except the one selected-limb pair. -/
theorem interactions_perm (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (((LoadByteChip.main input).operations offset).interactions).Perm
      (selectedRange input :: ((main input).operations offset).interactions) := by
  simp only [main, LoadByteChip.main, selectedRange,
    Readers.CPUState.circuit, AddressOperation.circuit, Readers.MemoryAccess.circuit,
    Readers.ITypeReader.circuit, Readers.RegisterWrite.circuit, circuit_norm]
  exact perm_insert_three _ _ _ _ _

end SP1Clean.LoadByteStaticChip
