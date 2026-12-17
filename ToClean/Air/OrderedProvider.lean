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

open Clean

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
  ∃ (bits : Vector F m) (bank : Bank Row m F), ∃ counts, bits.toList = flags ∧
    Ordered ch src f check bits bank ∧ StaticTable.Wired bits
      (fun i => gate bank.1[i.val] bank.2[i.val]) counts rows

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
  -- This reference channel is used only to apply the ranked provider theorem.
  let full : Channel F (ProvablePair field Row) := ⟨ch.name, fun _ _ => True⟩
  let dense := xs.map (fun r => ((1 : F), r))
  have bits : Binary dense := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact Or.inr rfl
  have all : selected dense = xs := by
    simp [selected, dense, List.filter_map, Function.comp_def]
  have bound : dense.length + m < ringChar F := by
    have len := same.length_eq
    rw [List.length_map] at len
    rw [show dense.length = xs.length from List.length_map _, ← len]
    exact (Nat.add_le_add_right (selected_length_le src) m).trans_lt small
  have compare (flags : Vector F m) (bank : Bank Row m F) :
      Ordered ch src f check flags bank ↔ Valid full dense flags bank := by
    rw [Ordered, Valid]
    apply and_congr_right
    intro padding
    obtain ⟨k, fit, tags, _, _⟩ := (TablePadding.equations_spec _).mp padding
    have projected : Binary (project f bank) := by
      simpa only [project, Vector.toList_map] using tags_binary bank.1 (bank.2.map f) tags
    rw [messages_iff ch _ _ binary projected (by simpa [project] using small), selected_project,
      ledger_iff full _ _ bits (tags_binary bank.1 bank.2 tags) (by simpa using bound), all]
    refine (and_congr_right' ?_).trans ((order bank ⟨k, fit, tags⟩).trans eq_comm)
    exact ⟨fun p => p.symm.trans same, fun p => same.trans p.symm⟩
  rw [← installed_iff full dense name xs unique bits bound all input mask]
  simp only [WiredOrder, Installed, compare]

end Clean.Air.Flat.PackedRows
