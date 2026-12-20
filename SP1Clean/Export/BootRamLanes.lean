module

public import SP1Clean.Export.BootRamBytes
public import Clean.Gadgets.IsZeroField

/-! # Live RAM bytes in the edit opening

Each original slot supplies eight old bytes and eight new bytes. Clean's
zero test witnesses the inverse of each nonzero byte. Multiplication by
the authenticated RAM tag removes both registers and vacant positions,
including when the shared source interval has a nonzero byte.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamLanes
open Circuit

/-- One RAM tag, a byte and its claimed contribution. -/
abbrev Lane := ProvablePair field (ProvablePair field field)

/-- A nonzero byte contributes the RAM tag of its slot. -/
@[expose] def weight (ram byte : SP1Field) : SP1Field := if byte = 0 then 0 else ram

theorem weight_off (byte : SP1Field) : weight 0 byte = 0 := by simp [weight]

private theorem gated (ram byte zero : SP1Field) (test : zero = if byte = 0 then 1 else 0) :
    ram * (1 - zero) = weight ram byte := by
  by_cases h : byte = 0 <;> simp [weight, test, h]

/-- The same arithmetic applies to the old and new byte in every physical position. -/
@[expose] def lane : FormalAssertion SP1Field Lane where
  main x := do
    let zero ← Gadgets.IsZeroField.circuit x.2.1
    assertZero (x.2.2 - x.1 * (1 - zero))
  Spec x := x.2.2 = weight x.1 x.2.1
  computableWitnesses := by computable_witnesses
  soundness := by
    circuit_proof_start [Gadgets.IsZeroField.circuit]
    subst input
    obtain ⟨test, claimed⟩ := h_holds
    exact (sub_eq_zero.mp claimed).trans (gated _ _ _ test)
  completeness := by
    circuit_proof_start [Gadgets.IsZeroField.circuit]
    subst input
    rw [sub_eq_zero, gated _ _ _ h_env]
    exact h_spec

theorem assumptions (x : Lane SP1Field) : lane.Assumptions x := trivial

theorem lookups (x : Var Lane SP1Field) (offset : Nat) :
    ((lane.main x).operations offset).lookups = [] := by
  simp [lane, Gadgets.IsZeroField.circuit, Gadgets.Equality.circuit, Gadgets.Equality.main, circuit_norm, Operations.lookups]

theorem interactions (x : Var Lane SP1Field) (offset : Nat) :
    ((lane.main x).operations offset).interactions = [] := by
  exact lane.base.interactions_eq_nil_of_channels_eq_nil rfl x offset

/-- Two vectors of eight weighted indicators for each existing edit slot. -/
abbrev Flags (n : Nat) := ProvableVector (ProvablePair (fields 8) (fields 8)) n

variable {n : Nat} {R : Type}

/-- Debit the live bytes removed from the public source. -/
@[expose] def before (a : BootRamBytes.Input n R) (z : Flags n R) (i : Fin n) (j : Fin 8) : Lane R :=
  (a.1.1[i.val].1.2.ram, a.2[i.val].before[j.val], z[i.val].1[j.val])

/-- Credit the live bytes installed by the edit. -/
@[expose] def after (a : BootRamBytes.Input n R) (z : Flags n R) (i : Fin n) (j : Fin 8) : Lane R :=
  (a.1.1[i.val].1.2.ram, a.2[i.val].after[j.val], z[i.val].2[j.val])

/-- Apply a local lane test to both existing byte columns, even on inactive slots. -/
@[expose] def Valid (test : Lane SP1Field → Prop) (a : BootRamBytes.Input n SP1Field) (z : Flags n SP1Field) : Prop :=
  ∀ (i : Fin n) (j : Fin 8), test (before a z i j) ∧ test (after a z i j)

/-- No additional validity condition is needed to supply the indicators. -/
theorem supply (a : BootRamBytes.Input n SP1Field) : ∃ z, Valid lane.Spec a z := by
  let z : Flags n SP1Field := Vector.ofFn fun i =>
    let ram := a.1.1[i.val].1.2.ram
    (a.2[i.val].before.map (weight ram), a.2[i.val].after.map (weight ram))
  refine ⟨z, fun i j => ?_⟩
  change z[i.val].1[j.val] = weight a.1.1[i.val].1.2.ram a.2[i.val].before[j.val] ∧
    z[i.val].2[j.val] = weight a.1.1[i.val].1.2.ram a.2[i.val].after[j.val]
  constructor <;> simp only [z, Vector.getElem_ofFn, Vector.getElem_map]

/-- Sum one old-byte column without merging lanes modulo the characteristic. -/
@[expose] def debit [Add R] [Zero R] (z : Flags n R) (j : Fin 8) : R :=
  (List.ofFn fun i : Fin n => z[i.val].1[j.val]).sum

/-- Sum one new-byte column over the same positions. -/
@[expose] def credit [Add R] [Zero R] (z : Flags n R) (j : Fin 8) : R :=
  (List.ofFn fun i : Fin n => z[i.val].2[j.val]).sum

end SP1Clean.Export.BootRamLanes
