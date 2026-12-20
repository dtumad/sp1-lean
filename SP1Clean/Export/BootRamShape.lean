module

import ToClean.Gadgets.TablePadding
public import SP1Clean.Export.PrivateRamCut
public import SP1Clean.Native.Operations.WordOrder
public import SP1Clean.Native.Operations.WordRangeCheck
public import SP1Clean.Math.SP1Field
public import SP1Clean.Semantics.Memory.MemoryTable

/-! # A public shape check for a maximal byte partition

One local check per row and a link check at each boundary force every byte
interval, independent of the lookup multiplicities. Two fixed sentinels handle
empty padding and tables whose last real row exactly fills the capacity.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamShape
open Circuit Semantics PrivateRamByte

/-- One eligibility bit and the full interval payload. -/
abbrev Mark := ProvablePair field MemoryIntervalRow

/-- The eligible row of a native interval. -/
@[expose] def active (r : MemoryInterval) : Mark SP1Field := (1, r.encode)

/-- All padding and unoccupied positions use the zero encoding. -/
@[expose] def blank : Mark SP1Field := (0, ⟨pointWord 0, pointWord 0, 0⟩)

/-- A virtual predecessor at zero whose value is distinct from all bytes. -/
@[expose] def first : Mark SP1Field := (1, ⟨pointWord 0, pointWord 0, 256⟩)

/-- Physical row constraints. Eligibility itself is checked by a shared prefix mask. -/
@[expose] def Proper (e : Mark SP1Field) : Prop :=
  Word.isU64 e.2.lower ∧ Word.isU64 e.2.upper ∧
  Word.toNat e.2.lower ≤ Word.toNat e.2.upper ∧ e.2.value.val < 256 ∧
  (e.1 ≠ 0 → e.2.lower ≠ e.2.upper) ∧ (e.1 ≠ 1 → e.2 = blank.2)

private theorem require (tag : SP1Field) (P : Prop) [Decidable P] :
    tag * (1 - if P then 1 else 0) = 0 ↔ (tag ≠ 0 → P) := by
  by_cases h : P <;> simp [h]

private theorem forbid (tag : SP1Field) (P : Prop) [Decidable P] :
    tag * (if P then 1 else 0) = 0 ↔ (tag ≠ 0 → ¬P) := by
  by_cases h : P <;> simp [h]

private theorem off (tag : SP1Field) : 1 - tag ≠ 0 ↔ tag ≠ 1 := sub_ne_zero.trans ne_comm

private theorem gates (e : Mark SP1Field) (same zero : SP1Field)
    (eq : same = if e.2.lower = e.2.upper then 1 else 0)
    (empty : zero = if e.2 = blank.2 then 1 else 0) :
    e.1 * same = 0 ∧ (1 - e.1) * (1 - zero) = 0 ↔
    (e.1 ≠ 0 → e.2.lower ≠ e.2.upper) ∧ (e.1 ≠ 1 → e.2 = blank.2) := by
  rw [eq, empty, forbid, require, off]

private theorem eval_blank (env : Environment SP1Field) :
    ProvableStruct.Clean.eval env (const (M := MemoryIntervalRow) blank.2) = blank.2 := by
  rw [← ProvableStruct.Clean.eval_eq_eval, ProvableType.Clean.eval_const]

/-- A strict interval on real rows and a fixed payload on all other rows. -/
@[expose] def row : FormalAssertion SP1Field Mark where
  main e := do
    assertion WordRangeCheck.circuit e.2.lower
    assertion WordRangeCheck.circuit e.2.upper
    assertion (WordOrder.circuit false) (e.2.lower, e.2.upper)
    assertion (Gadgets.ToBits.rangeCheck 8 (by decide)) e.2.value
    let same ← Gadgets.IsEqual.circuit (α := Word) (e.2.lower, e.2.upper)
    let zero ← Gadgets.IsEqual.circuit (α := MemoryIntervalRow) (e.2, const (M := MemoryIntervalRow) blank.2)
    assertZero (e.1 * same)
    assertZero ((1 - e.1) * (1 - zero))
  Spec := Proper
  computableWitnesses := by computable_witnesses [eval_blank]
  soundness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Spec, WordRangeCheck.Assumptions,
      WordOrder.circuit, Gadgets.ToBits.rangeCheck, Gadgets.IsEqual.circuit,
      Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions, eval_blank]
    subst input
    obtain ⟨l, u, le, b, eq, zero, ok⟩ := h_holds
    exact ⟨l, u, le ⟨l, u⟩, b, (gates _ _ _ eq zero).mp ok⟩
  completeness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Spec, WordRangeCheck.Assumptions,
      WordOrder.circuit, Gadgets.ToBits.rangeCheck, Gadgets.IsEqual.circuit,
      Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions, eval_blank]
    subst input
    obtain ⟨l, u, le, b, ok⟩ := h_spec
    exact ⟨l, u, ⟨⟨l, u⟩, le⟩, b, (gates _ _ _ h_env.1 h_env.2).mpr ok⟩

/-- Adjacent real rows abut and disagree. The last real row ends at the RAM bound. -/
@[expose] def Link (a b : Mark SP1Field) : Prop :=
  (b.1 ≠ 0 → a.2.upper = b.2.lower) ∧ (b.1 ≠ 0 → a.2.value ≠ b.2.value) ∧
  (a.1 ≠ 0 → b.1 ≠ 1 → a.2.upper = pointWord (2^48))

private theorem links (a b : Mark SP1Field) (touch same stop : SP1Field)
    (adj : touch = if a.2.upper = b.2.lower then 1 else 0)
    (eq : same = if a.2.value - b.2.value = 0 then 1 else 0)
    (last : stop = if a.2.upper = pointWord (2^48) then 1 else 0) :
    b.1 * (1 - touch) = 0 ∧ b.1 * same = 0 ∧ a.1 * (1 - b.1) * (1 - stop) = 0 ↔ Link a b := by
  have different : same = if a.2.value = b.2.value then 1 else 0 := by
    simpa only [sub_eq_zero] using eq
  rw [adj, different, last, Link, require, forbid, require, mul_ne_zero_iff, off, and_imp]

/-- This assertion also applies at the two virtual boundaries. -/
@[expose] def link : FormalAssertion SP1Field (ProvablePair Mark Mark) where
  main x := do
    let a := x.1
    let b := x.2
    let touch ← Gadgets.IsEqual.circuit (α := Word) (a.2.upper, b.2.lower)
    let same ← Gadgets.IsZeroField.circuit (a.2.value - b.2.value)
    let stop ← Gadgets.IsEqual.circuit (α := Word) (a.2.upper, const (M := Word) (pointWord (2^48)))
    assertZero (b.1 * (1 - touch))
    assertZero (b.1 * same)
    assertZero (a.1 * (1 - b.1) * (1 - stop))
  Spec x := Link x.1 x.2
  computableWitnesses := by computable_witnesses
  soundness := by
    circuit_proof_start [Gadgets.IsZeroField.circuit, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec,
      Gadgets.IsEqual.Assumptions, ProvableType.Clean.eval_const, Vector.map_id_fun', id_eq]
    subst input
    obtain ⟨adj, eq, last, ok⟩ := h_holds
    exact (links _ _ _ _ _ adj eq last).mp ok
  completeness := by
    circuit_proof_start [Gadgets.IsZeroField.circuit, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec,
      Gadgets.IsEqual.Assumptions, ProvableType.Clean.eval_const, Vector.map_id_fun', id_eq]
    subst input
    exact (links _ _ _ _ _ h_env.1 h_env.2.1 h_env.2.2).mpr h_spec

end SP1Clean.Export.BootRamShape
