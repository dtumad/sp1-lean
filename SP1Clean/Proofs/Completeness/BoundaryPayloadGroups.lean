module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadPrefixLedger

/-! # Witness inputs for complete contributing retirements

Each group retains the ordered original RAM and host contributions. Its two
whole-cut payloads exclude the temporary prefixes created while summing the group.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

/-- Data to construct every private prefix row and the terminal retirement row. -/
structure RetirementGroup where
  /-- The CPU clock shared by the sources of this group's receipts. -/
  clock : ℕ
  /-- Every contribution at that clock, retaining duplicate receipts. -/
  receipts : List (Contribution SP1Field)
  /-- Live boundary payload size immediately before the retirement, in bytes. -/
  before : ℕ
  /-- Live boundary payload size immediately after the retirement, in bytes. -/
  after : ℕ

/-- Total unpadded removals from the original receiver outputs. -/
@[expose] def RetirementGroup.consumed (g : RetirementGroup) : ℕ :=
  (g.receipts.map (fun c => Address.toNat c.consumed)).sum

/-- Total unpadded additions from the original receiver outputs. -/
@[expose] def RetirementGroup.produced (g : RetirementGroup) : ℕ :=
  (g.receipts.map (fun c => Address.toNat c.produced)).sum

/-- Natural accounting and representability required by the installed circuit for this group. -/
structure RetirementGroup.Valid (g : RetirementGroup) (limit : ℕ) : Prop where
  nonempty : g.receipts ≠ []
  sameClock : ∀ c ∈ g.receipts, c.source.clock = Address.ofNat g.clock
  bounded : ∀ c ∈ g.receipts, Address.Bounded c.consumed ∧ Address.Bounded c.produced
  clockFits : g.clock + 1 < 2^48
  countFits : g.receipts.length < 2^48
  consumedFits : g.consumed < 2^48
  producedFits : g.produced < 2^48
  beforeFits : g.before < 2^48
  afterFits : g.after < 2^48
  account : g.after + g.consumed = g.before + g.produced
  peak : g.after ≤ limit

/-- Exact physical parts, including repeated and zero-change contributions. -/
@[expose] def RetirementGroup.parts (g : RetirementGroup) : List (Part SP1Field) := compileParts 0 0 0 g.receipts

/-- A single row closes the complete group and advances the sparse cut cursor. -/
@[expose] def RetirementGroup.retirement (g : RetirementGroup) (previousRank : ℕ) : Retirement SP1Field :=
  Retirement.encode g.clock g.receipts.length previousRank g.before g.after g.consumed g.produced

/-- The canonical retirement passes its local constraints at the sparse predecessor rank. -/
theorem RetirementGroup.retirement_valid {g : RetirementGroup} {limit : ℕ} (valid : g.Valid limit)
    (previousRank : ℕ) (ordered : previousRank ≤ g.clock) : (g.retirement previousRank).Valid limit :=
  Retirement.encode_valid limit _ _ _ _ _ _ _ ordered valid.clockFits valid.beforeFits valid.afterFits
    valid.consumedFits valid.producedFits valid.account valid.peak

/-- Every canonical prefix satisfies the local group circuit. -/
theorem RetirementGroup.parts_valid {g : RetirementGroup} {limit : ℕ} (valid : g.Valid limit) :
    ∀ r ∈ g.parts, r.Valid := by
  apply compileParts_valid 0 0 0 g.receipts valid.bounded
  · simpa only [Nat.zero_add] using valid.countFits
  · simpa only [RetirementGroup.consumed,Nat.zero_add] using valid.consumedFits
  · simpa only [RetirementGroup.produced,Nat.zero_add] using valid.producedFits

end SP1Clean.BoundaryPayload
