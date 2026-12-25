/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.LogUpCircuit

/-! # Total inputs for homogeneous channels

When the physical inventory is already known to contain exactly the declared
slots of one channel, no rejection or fallback is needed to extract a scan input.
-/

public section

namespace Clean.Air.Flat.LogUpCircuit

variable {F : Type} [FiniteField F] (ch : RawChannel F) (slots : Nat) (rows : List (Interaction F))

/-- Keep every physical occurrence, including the zero-weight rows. -/
def ofLedger (length : rows.length = slots) (channel : ∀ r ∈ rows, r.channel = ch) :
    Input ch.arity slots F :=
  (pack? ch slots rows).get (pack?_isSome ch slots rows length.le
    (fun r mem => r.same_size.trans (congrArg RawChannel.arity (channel r mem))))

theorem ofLedger_balanced [DecidableEq F] (length : rows.length = slots)
    (channel : ∀ r ∈ rows, r.channel = ch) :
    Balanced (ofLedger ch slots rows length channel) ↔ LogUpBalanced rows :=
  pack?_balanced (Option.some_get _).symm

end Clean.Air.Flat.LogUpCircuit
