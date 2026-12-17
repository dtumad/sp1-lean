module

public import ToClean.Air.HintIndex

/-! # Meaning of a keyed private hint read

Clean's witness IR evaluates each radix page through the untrusted prover hint. This evaluation
law exposes the resulting index as a function of the decoded UInt64 key and that hint alone.
-/

@[expose] public section

open Clean

namespace Witgen.HintIndex

variable {F : Type} [FiniteField F]

/-- One radix page lookup in the private index. -/
def lookupDigit (name : String) (hint : ProverHint F) (key page : UInt64) (digit : ℕ) : UInt64 :=
  let slot := page * 256 + key / UInt64.ofNat (256 ^ (7-digit)) % 256
  UInt64.ofNat (FiniteField.val (((hint (name ++ ".index") 1)[slot.toNat]?.getD default)[0]))

/-- The actual row selected by all eight radix reads, including the absent sentinel. -/
def lookupRow (name : String) (hint : ProverHint F) (key : UInt64) : UInt64 :=
  (List.range 8).foldl (lookupDigit name hint key) 1

/-- The exported index program follows exactly the same radix path as the decoded lookup. -/
theorem eval_row (name : String) (k : U64Expr F) (ctx : Ctx F) :
    (row name k).eval ctx = lookupRow name ctx.env.hint (k.eval ctx) := by
  simp only [row,rowKeys,List.foldl_cons,List.foldl_nil,lookupRow]
  generalize digits : List.range 8 = ds
  let step (page : U64Expr F) (digit : ℕ) : U64Expr F :=
    (.hintGet (name ++ ".index") 1
      (page * 256 + (k / .const (UInt64.ofNat (256 ^ (7 - digit)))) % 256) 0 : FExpr F).val
  have fold (digits : List ℕ) (page : U64Expr F) :
      (digits.foldl step page).eval ctx =
        digits.foldl (lookupDigit name ctx.env.hint (k.eval ctx)) (page.eval ctx) := by
    induction digits generalizing page with
    | nil => rfl
    | cons d ds ih => exact ih (step page d)
  exact fold ds 1

end Witgen.HintIndex
