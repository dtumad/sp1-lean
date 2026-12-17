module

public import ToClean.Air.MembershipPorts
public import ToClean.Air.WeightedPayloadTable
public import ToClean.Air.TableRefill

/-! # Replacing a native membership table from its funded publications

A sparse opening carries complete tagged messages at field multiplicities. Restore the
fixed table at its original height with the same balance on every channel. This supplies
the replacement needed by Clean's ensemble witness when the other rows are retained.
-/

@[expose] public section
open Clean

namespace Clean.StaticTable
open Circuit Air.Flat

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- Retain the order and multiplicity of every nonzero physical publication. -/
def fundedMembershipPorts (Row : TypeMap) [ProvableType Row] (physical : Air.Flat.Table F) : List (MembershipPort Row F) :=
  (membershipPorts Row physical).filter (fun e => decide (e.2 ≠ 0))

/-- Nonzero ports, including cancelling occurrences, have the exact native balance. -/
theorem fundedMembershipPorts_balance (t : StaticTable F Row) (bound : t.height < UInt64.size)
    (physical : Air.Flat.Table F) (same : physical.component = t.component bound) (key : Array F) :
    balanceOf ((fundedMembershipPorts Row physical).map fun e => t.channel.emittedValue e.2 e.1) key =
      balanceOf (physical.interactionsWith t.channel.toRaw) key := by
  rw [t.membershipPorts_ledger bound physical same]
  refine Eq.trans ?_ (balanceOf_filter_nonzero _ key)
  rw [List.filter_map]
  rfl

/-- Build the native membership AIR directly from its authenticated tagged publications. -/
def realizeMembership (t : StaticTable F Row) (bound : t.height < UInt64.size) (ports : List (MembershipPort Row F))
    (valid : ∀ e ∈ ports, e.2 ≠ 0 → e.1.eligible = 1 ∧ t.Spec e.1.payload) (data : ProverData F) : Air.Flat.Table F :=
  let counts := t.membershipCounts ports valid
  t.buildMembership bound (fun i => counts[i]) data

/-- A membership provider can only publish on its own tagged channel. -/
private theorem silent (t : StaticTable F Row) (bound : t.height < UInt64.size)
    (physical : Air.Flat.Table F) (same : physical.component = t.component bound) {ch : RawChannel F} (other : ch ≠ t.channel.toRaw) :
    physical.interactionsWith ch = [] := by
  apply physical.interactionsWith_nil_of_channel_not_mem
  rw [same]
  change ch ∉ [t.channel.toRaw]
  simpa only [List.mem_singleton] using other

/-- Any checked ledger at the native signed balances can replace the installed provider,
even when several eligible rows contain the same payload. -/
theorem realizeMembership_replacement (t : StaticTable F Row) (bound : t.height < UInt64.size)
    (physical : Air.Flat.Table F) (same : physical.component = t.component bound) (ports : List (MembershipPort Row F))
    (valid : ∀ e ∈ ports, e.2 ≠ 0 → e.1.eligible = 1 ∧ t.Spec e.1.payload)
    (balanced : ∀ key, balanceOf (ports.map fun e => t.channel.emittedValue e.2 e.1) key =
      balanceOf (physical.interactionsWith t.channel.toRaw) key) (data : ProverData F) :
    physical.Replacement (t.realizeMembership bound ports valid data) := by
  let new := t.realizeMembership bound ports valid data
  have oldHeight := physical.fixed_rows_match
  rw [same] at oldHeight
  have newShape : new.component = t.component bound := rfl
  have newHeight := new.fixed_rows_match
  rw [newShape] at newHeight
  obtain ⟨checked,_,_,funds⟩ := t.weightedMembership_checked bound ports valid data
  refine ⟨newShape.trans same.symm,newHeight.1.trans oldHeight.1.symm,checked,?_⟩
  intro ch key
  by_cases used : ch = t.channel.toRaw
  · exact used ▸ (funds key).trans (balanced key)
  · change balanceOf (new.interactionsWith ch) key = _
    rw [silent t bound new newShape used,silent t bound physical same used]

end Clean.StaticTable
