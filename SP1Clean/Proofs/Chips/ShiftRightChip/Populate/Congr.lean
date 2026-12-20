/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Proofs.Chips.ShiftRightChip.Populate
import Mathlib.Data.List.GetD
import ToClean.Circuit.ComputableWitnesses
import ToClean.Circuit.WitgenEval
import SP1ToMathlib.General

/-! # Locality of the right-shift witness

Each witness site reads only its declared inputs. The formal chip uses
these laws when proving that the witnesses are computable.
-/

public section

open Clean

namespace SP1Clean.ShiftRightChip

variable {p : ℕ} [Fact p.Prime] (env env' : ProverEnvironment (ZMod p))

attribute [local circuit_norm ↓] Clean.BExpr.eval_feq_iff

/-- Congruence for the inverted power encodings. -/
@[computable_witnesses_law] theorem vPowersInvIR_congr (c0e : Expression (ZMod p))
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e) :
    (vPowersInvIR c0e).eval env = (vPowersInvIR c0e).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [vPowersInvIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i <;> simp only [circuit_norm, -Witgen.u64Wrap, hc]

/-- Congruence for the low bit-split. -/
@[computable_witnesses_law] theorem lowerLimbIR_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (lowerLimbIR f b c0e).eval env = (lowerLimbIR f b c0e).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [lowerLimbIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i <;>
    simp only [effU, bitModU, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, circuit_norm, -Witgen.u64Wrap,
      hB 0 (by omega), hB 1 (by omega), hB 2 (by omega), hB 3 (by omega), hc, hf 0 (by omega), hf 1 (by omega)]

/-- Congruence for the high bit-split. -/
@[computable_witnesses_law] theorem higherLimbIR_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (higherLimbIR f b c0e).eval env = (higherLimbIR f b c0e).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [higherLimbIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i <;>
    simp only [effU, bitModU, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, circuit_norm, -Witgen.u64Wrap,
      hB 0 (by omega), hB 1 (by omega), hB 2 (by omega), hB 3 (by omega), hc, hf 0 (by omega), hf 1 (by omega)]

/-- Congruence for a `limb_result` cell. -/
private theorem lrF_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) (i : ℕ) :
    Witgen.FExprOver.eval { env := env } (lrF f b c0e i)
      = Witgen.FExprOver.eval { env := env' } (lrF f b c0e i) := by
  rcases Nat.lt_or_ge i 4 with hlt | hge
  · interval_cases i <;>
      simp only [lrF, effU, bitModU, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, circuit_norm, -Witgen.u64Wrap,
        hB 0 (by omega), hB 1 (by omega), hB 2 (by omega), hB 3 (by omega), hc, hf 0 (by omega), hf 1 (by omega)]
  · have hz : lrF f b c0e i = 0 := by
      simp only [lrF]
      rw [List.getD_eq_default]
      simp
      omega
    rw [hz]
    rfl

/-- Congruence for the `limb_result` reassembly. -/
@[computable_witnesses_law] theorem limbResultIR_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (limbResultIR f b c0e).eval env = (limbResultIR f b c0e).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [limbResultIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i
  · exact lrF_congr env env' f b c0e hB hc hf 0
  · exact lrF_congr env env' f b c0e hB hc hf 1
  · exact lrF_congr env env' f b c0e hB hc hf 2
  · exact lrF_congr env env' f b c0e hB hc hf 3

/-- Congruence for the arithmetic sign bit. -/
private theorem bMsbF_congr (f : Vector (Expression (ZMod p)) 4) (b : Word (Expression (ZMod p)))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    Witgen.FExprOver.eval { env := env } (bMsbF f b)
      = Witgen.FExprOver.eval { env := env' } (bMsbF f b) := by
  have hm3 := U16MSBOperation.populate_msbF_congr { env := env } { env := env' }
    (.expr b[3]) (by simpa [circuit_norm] using hB 3 (by omega))
  have hm1 := U16MSBOperation.populate_msbF_congr { env := env } { env := env' }
    (.expr b[1]) (by simpa [circuit_norm] using hB 1 (by omega))
  simp only [bMsbF, circuit_norm, -Witgen.u64Wrap, hm3, hm1, hf 1 (by omega), hf 3 (by omega)]

/-- Congruence for the one-cell sign-bit payload. -/
@[computable_witnesses_law] theorem bMsbIR_congr (f : Vector (Expression (ZMod p)) 4) (b : Word (Expression (ZMod p)))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (bMsbIR f b).eval env = (bMsbIR f b).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [bMsbIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i
  simpa using bMsbF_congr env env' f b hB hf

/-- Congruence for the `b_msb · v_0123` product. -/
@[computable_witnesses_law] theorem sraMsbV0123IR_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (sraMsbV0123IR f b c0e).eval env = (sraMsbV0123IR f b c0e).eval env' := by
  have hbm := bMsbF_congr env env' f b hB hf
  apply Vector.ext
  intro i hi
  simp only [sraMsbV0123IR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i
  simp only [circuit_norm, -Witgen.u64Wrap, hbm, hc]

/-- Congruence for the arithmetic sign fill. -/
private theorem sraFillF_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    Witgen.FExprOver.eval { env := env } (sraFillF f b c0e)
      = Witgen.FExprOver.eval { env := env' } (sraFillF f b c0e) := by
  have hbm := bMsbF_congr env env' f b hB hf
  simp only [sraFillF, circuit_norm, -Witgen.u64Wrap, hbm, hc]

/-- Congruence for the 64-bit sign fill. -/
private theorem mFillF_congr (f : Vector (Expression (ZMod p)) 4) (b : Word (Expression (ZMod p)))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    Witgen.FExprOver.eval { env := env } (mFillF f b)
      = Witgen.FExprOver.eval { env := env' } (mFillF f b) := by
  have hbm := bMsbF_congr env env' f b hB hf
  simp only [mFillF, circuit_norm, -Witgen.u64Wrap, hbm]

/-- Congruence for the byte-shift selector. -/
@[computable_witnesses_law] theorem shiftU16IR_congr (f : Vector (Expression (ZMod p)) 4) (c0e : Expression (ZMod p))
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (shiftU16IR f c0e).eval env = (shiftU16IR f c0e).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [shiftU16IR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i <;>
    simp only [byteShiftU, circuit_norm, -Witgen.u64Wrap, hc, hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega)]

/-- Congruence for a result-word cell. -/
private theorem aF_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) (j : ℕ) :
    Witgen.FExprOver.eval { env := env } (aF f b c0e j)
      = Witgen.FExprOver.eval { env := env' } (aF f b c0e j) := by
  have hlr0 := lrF_congr env env' f b c0e hB hc hf 0
  have hlr1 := lrF_congr env env' f b c0e hB hc hf 1
  have hlr2 := lrF_congr env env' f b c0e hB hc hf 2
  have hlr3 := lrF_congr env env' f b c0e hB hc hf 3
  have hfl := sraFillF_congr env env' f b c0e hB hc hf
  have hmf := mFillF_congr env env' f b hB hf
  have hEL : ∀ (n : ℕ) (l : List (Clean.FExpr (ZMod p))),
      (∀ x ∈ l, Witgen.FExprOver.eval { env := env } x = Witgen.FExprOver.eval { env := env' } x) →
      Witgen.FExprOver.evalList { env := env } n l = Witgen.FExprOver.evalList { env := env' } n l := by
    intro n l
    induction l generalizing n with
    | nil => intro _; rfl
    | cons a t ih =>
      intro h
      cases n with
      | zero => exact h a (List.mem_cons_self ..)
      | succ m => exact ih m fun x hx => h x (List.mem_cons_of_mem _ hx)
  have hsum : ∀ i : ℕ, Witgen.FExprOver.eval { env := env } (lrF f b c0e i + sraFillF f b c0e)
      = Witgen.FExprOver.eval { env := env' } (lrF f b c0e i + sraFillF f b c0e) := fun i => by
    simp only [circuit_norm, -Witgen.u64Wrap, lrF_congr env env' f b c0e hB hc hf i, hfl]
  have hloC : Witgen.FExprOver.eval { env := env } (loF1 f b c0e)
      = Witgen.FExprOver.eval { env := env' } (loF1 f b c0e) := by
    simp only [loF1, byteShiftU, circuit_norm, -Witgen.u64Wrap, hc, hf 0 (by omega), hf 1 (by omega), hlr1, hfl, hmf]
  have hmsbC := U16MSBOperation.populate_msbF_congr { env := env } { env := env' }
    (loF1 f b c0e) hloC
  rcases Nat.lt_or_ge j 4 with hlt | hge
  · interval_cases j <;>
      (simp only [aF, byteShiftU, circuit_norm, -Witgen.u64Wrap, hc, hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), hmsbC, hloC,
        hlr0, hlr1, hfl]
       rw [hEL _ _ (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first
            | exact hlr0
            | exact hlr1
            | exact hlr2
            | exact hsum 3
            | exact hmf)])
  · have hz : aF f b c0e j = 0 := by
      unfold aF
      split <;> first | rfl | omega
    rw [hz]
    rfl

/-- Congruence for the result word. -/
@[computable_witnesses_law] theorem populateAIR_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (populateAIR f b c0e).eval env = (populateAIR f b c0e).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [populateAIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i
  · exact aF_congr env env' f b c0e hB hc hf 0
  · exact aF_congr env env' f b c0e hB hc hf 1
  · exact aF_congr env env' f b c0e hB hc hf 2
  · exact aF_congr env env' f b c0e hB hc hf 3

/-- Congruence for the word-variant sign bit. -/
@[computable_witnesses_law] theorem srwMsbIR_congr (f : Vector (Expression (ZMod p)) 4)
    (b : Word (Expression (ZMod p))) (c0e : Expression (ZMod p))
    (hB : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment b[i] = Expression.eval env'.toEnvironment b[i])
    (hc : Expression.eval env.toEnvironment c0e = Expression.eval env'.toEnvironment c0e)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (srwMsbIR f b c0e).eval env = (srwMsbIR f b c0e).eval env' := by
  have ha1 := aF_congr env env' f b c0e hB hc hf 1
  have hmsbC := U16MSBOperation.populate_msbF_congr { env := env } { env := env' }
    (aF f b c0e 1) ha1
  apply Vector.ext
  intro i hi
  simp only [srwMsbIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i
  simp only [circuit_norm, -Witgen.u64Wrap, hmsbC, hf 2 (by omega), hf 3 (by omega)]

/-- Congruence for the word-immediate product. -/
@[computable_witnesses_law] theorem wordImmIR_congr (f : Vector (Expression (ZMod p)) 4) (imm_c : Expression (ZMod p))
    (himm : Expression.eval env.toEnvironment imm_c = Expression.eval env'.toEnvironment imm_c)
    (hf : ∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment f[i] = Expression.eval env'.toEnvironment f[i]) :
    (wordImmIR f imm_c).eval env = (wordImmIR f imm_c).eval env' := by
  apply Vector.ext
  intro i hi
  simp only [wordImmIR]
  rw [Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields, Clean.WitgenIR.getElem_eval_ofCompositeFExpr_fields]
  interval_cases i
  simp only [circuit_norm, -Witgen.u64Wrap, himm, hf 2 (by omega), hf 3 (by omega)]

end SP1Clean.ShiftRightChip
