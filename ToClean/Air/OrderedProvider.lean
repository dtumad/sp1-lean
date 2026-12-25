/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.PackedProvider
public import ToClean.Air.SelectedPayloads

/-! # Providers with an independent order check

A Clean provider sometimes has a local rule for recovering its full rows
from a multiset of smaller messages. The channel can then carry the projection
alone. The existing ranked provider proves the physical cell and padding
contract once the local check determines the ordered list.
-/

@[expose] public section

namespace Clean.Air.Flat.PackedRows
open Circuit Gadgets

variable {F : Type} [FiniteField F] {Row Msg : TypeMap} {m : Nat}

/-- Project the payload while keeping the gate of every physical site. -/
def project (f : Row F → Msg F) (bank : Bank Row m F) : List (F × Msg F) :=
  bank.1.toList.zip (bank.2.toList.map f)

theorem selected_project (f : Row F → Msg F) (bank : Bank Row m F) :
    selected (project f bank) = (selected (bank.1.toList.zip bank.2.toList)).map f := by
  simp only [project, List.zip_map_right, selected, List.filter_map, List.map_map]
  rfl

variable [ProvableType Msg] (ch : Channel F Msg) (src : List (F × Msg F)) (f : Row F → Msg F)

/-- The order check can inspect the whole bank. Only the projected messages
participate in the auxiliary balance. -/
def Ordered (check : Bank Row m F → Prop) (flags : Vector F m) (bank : Bank Row m F) : Prop :=
  TablePadding.Equations (flags, bank.1) ∧ check bank ∧
    LogUpBalanced (messages ch src (project f bank))

variable [ProvableType Row]

/-- Wire the complete physical rows, including the original count column. -/
def WiredOrder (m : Nat) (check : Bank Row m F → Prop) (flags : List F) (rows : List (Array F)) : Prop :=
  WiredWith m (Ordered ch src f check) flags rows

omit [ProvableType Row] in
/-- A local order constraint and a permutation of projected keys determine all active rows. -/
theorem ordered_iff (check : Bank Row m F → Prop) (xs : List (Row F))
    (binary : Binary src) (small : src.length + m < ringChar F)
    (same : (selected src).Perm (xs.map f))
    (order : ∀ b : Bank Row m F, (PrefixMask.circuit m).Spec b.1 →
      (check b ∧ ((selected (b.1.toList.zip b.2.toList)).map f).Perm (xs.map f) ↔
        selected (b.1.toList.zip b.2.toList) = xs))
    (flags : Vector F m) (bank : Bank Row m F) :
    Ordered ch src f check flags bank ↔ Canonical xs flags bank := by
  rw [Ordered, canonical_spec]
  apply and_congr_right
  intro padding
  obtain ⟨k, fit, tags, _, _⟩ := (TablePadding.equations_spec _).mp padding
  have projected : Binary (project f bank) := by
    simpa only [project, Vector.toList_map] using tags_binary bank.1 (bank.2.map f) tags
  rw [messages_iff ch _ _ binary projected (by simpa [project] using small), selected_project]
  refine (and_congr_right' ?_).trans (order bank ⟨k, fit, tags⟩)
  exact ⟨fun p => p.symm.trans same, fun p => same.trans p.symm⟩

/-- An order check and the projected multiset must recover exactly the
original rows in both directions. The projection itself may have collisions. -/
theorem wiredOrder_iff [DecidableEq (Row F)] (check : Bank Row m F → Prop)
    (name : String) (xs : List (Row F)) (unique : xs.Nodup)
    (binary : Binary src) (small : src.length + m < ringChar F)
    (same : (selected src).Perm (xs.map f))
    (order : ∀ b : Bank Row m F, (PrefixMask.circuit m).Spec b.1 →
      (check b ∧ ((selected (b.1.toList.zip b.2.toList)).map f).Perm (xs.map f) ↔
        selected (b.1.toList.zip b.2.toList) = xs))
    {width : Nat} (input : TableSlots.Input width m F) (mask : (PrefixMask.circuit m).Spec input.1) :
    WiredOrder ch src f m check input.1.toList (input.2.toList.map Vector.toArray) ↔
      ∃ counts : Vector F (StaticTable.ofRows name xs).height,
        (TableSlots.opened input).map Vector.toArray =
          (StaticTable.ofRows name xs).payloadCells counts.toList := by
  exact wiredWith_opened_iff (Ordered ch src f check) name xs unique
    (ordered_iff ch src f check xs binary small same order) input mask

end Clean.Air.Flat.PackedRows
