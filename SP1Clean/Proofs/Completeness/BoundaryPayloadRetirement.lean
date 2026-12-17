module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadParts

/-! # Compiling a complete signed change at one retirement

The previous contributing retirement may be separated from the next one by any
number of guest events. The canonical clock cursor advances directly to this
event's successor rank. Only the completed event carries a public peak test.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

/-- The canonical retirement row with its two authenticated whole-cut payloads. -/
@[expose] def Retirement.encode (clock count previous before after consumed produced : ℕ) : Retirement SP1Field :=
  ⟨Address.ofNat clock,Address.ofNat count,Address.ofNat previous,Address.ofNat (clock+1),
    BoundaryPayload.encode SP1Prime before after consumed produced,1⟩

/-- Each canonical row passes the locally checked signed step, clock order and final bound. -/
theorem Retirement.encode_valid (limit clock count previous before after consumed produced : ℕ)
    (ordered : previous ≤ clock) (clockFit : clock+1 < 2^48)
    (b : before < 2^48) (a : after < 2^48) (c : consumed < 2^48) (d : produced < 2^48)
    (law : after+consumed = before+produced) (bounded : after ≤ limit) :
    (Retirement.encode clock count previous before after consumed produced).Valid limit := by
  have advance : AddressSum.Spec (p := SP1Prime) ⟨Address.ofNat clock,#v[1,0,0],Address.ofNat (clock+1)⟩ :=
    AddressSum.spec_ofNat clock 1 clockFit
  refine ⟨Or.inr rfl,advance,Address.bounded_ofNat _,?_,BoundaryPayload.encode_valid _ _ _ _ _ b a c d law bounded⟩
  simpa only [Retirement.encode,Address.toNat_ofNat _ (by omega : previous < 2^48),
    Address.toNat_ofNat _ (by omega : clock < 2^48)] using ordered

/-- The summary names the authentic clock, number of receipts, and both full sums. -/
theorem Retirement.encode_summary (clock count previous before after consumed produced : ℕ) :
    (Retirement.encode clock count previous before after consumed produced).summary =
      Prefix.encode (Address.ofNat clock) count consumed produced := rfl

end SP1Clean.BoundaryPayload
