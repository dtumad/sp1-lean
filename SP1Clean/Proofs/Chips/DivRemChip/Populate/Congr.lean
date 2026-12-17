module

import ToClean.Circuit.WitgenEval
public import SP1Clean.Proofs.Chips.DivRemChip.Populate.FE

/-! # Locality of the DivRem witness payloads

Two prover environments that agree on the operand reads, `is_real` and the seven selectors
produce the same witnesses. This argument works for arbitrary inputs and selectors. The
semantic evaluation lemmas for honest operands additionally require bounds on the words.

Evaluate the packed operands and the quotient and remainder dispatch once. Then use
`wordFOfU64_eval` to transport equality to each limb. Keeping these computations folded
avoids repeating the dispatch proof under every result, sign and comparison cell. -/

public section

namespace SP1Clean.DivRemChip

open Circuit

variable {p : ℕ} [Fact p.Prime]
variable (selectors : Vector (Expression (ZMod p)) 7)

section CalculusCongr

variable (env env' : ProverEnvironment (ZMod p))

/-- The derived flags agree whenever the selector inputs do. -/
theorem flagF_congr (hselectors : ∀ i (hi : i < 7), Expression.eval env.toEnvironment selectors[i] =
      Expression.eval env'.toEnvironment selectors[i]) (k : ℕ) (hk : k < 8) :
    (flagF selectors k).eval { env := env } = (flagF selectors k).eval { env := env' } := by
  interval_cases k <;> simp only [flagF, selectorF, circuit_norm, hselectors]

/-- The remainder dispatch agrees when the operand and selector values agree. -/
theorem remBitsU_congr (hselectors : ∀ i (hi : i < 7), Expression.eval env.toEnvironment selectors[i] =
      Expression.eval env'.toEnvironment selectors[i]) (b c : Witgen.U64Expr (ZMod p))
    (hb : b.eval { env := env } = b.eval { env := env' })
    (hc : c.eval { env := env } = c.eval { env := env' }) :
    (remBitsU selectors b c).eval { env := env } = (remBitsU selectors b c).eval { env := env' } := by
  simp only [remBitsU, negU, neg32U, low32U, sext32U, srem32U, sremU, flagF, selectorF,
    circuit_norm, -Witgen.u64Wrap, hb, hc, hselectors]

private theorem quotBitsU_congr (hselectors : ∀ i (hi : i < 7), Expression.eval env.toEnvironment selectors[i] =
      Expression.eval env'.toEnvironment selectors[i]) (b c : Witgen.U64Expr (ZMod p))
    (hb : b.eval { env := env } = b.eval { env := env' })
    (hc : c.eval { env := env } = c.eval { env := env' }) :
    (quotBitsU selectors b c).eval { env := env } = (quotBitsU selectors b c).eval { env := env' } := by
  simp only [quotBitsU, allOnesU, negU, neg32U, low32U, sext32U, sdiv32U, sdivU, flagF,
    selectorF, circuit_norm, -Witgen.u64Wrap, hb, hc, hselectors]

private theorem wordU_congr (w : Word (Expression (ZMod p)))
    (h : ∀ i (hi : i < 4), Expression.eval env.toEnvironment w[i] =
      Expression.eval env'.toEnvironment w[i]) :
    (wordU w).eval { env := env } = (wordU w).eval { env := env' } := by
  simp only [wordU, circuit_norm, -Witgen.u64Wrap, h 0 (by decide), h 1 (by decide),
    h 2 (by decide), h 3 (by decide)]

/-- A packed value determines all four result limbs, without a premise on the original reads. -/
private theorem wordFOfU64_congr {x : Witgen.U64Expr (ZMod p)}
    (hx : x.eval { env := env } = x.eval { env := env' }) (i : ℕ) (hi : i < 4) :
    ((wordFOfU64 x)[i]).eval { env := env } = ((wordFOfU64 x)[i]).eval { env := env' } :=
  (wordFOfU64_eval env x (bv := (x.eval { env := env' }).toBitVec)
    (congrArg UInt64.toNat hx) i hi).trans
    (wordFOfU64_eval env' x (bv := (x.eval { env := env' }).toBitVec) rfl i hi).symm

/-- Assemble a flattened witness from its cell equalities. -/
private theorem fieldsCongr {n : ℕ} {v : Vector (Witgen.FExpr (ZMod p)) n}
    (cells : ∀ i (hi : i < n), v[i].eval { env := env } = v[i].eval { env := env' }) :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields n) v).eval env =
      (Witgen.WitgenIR.ofCompositeFExpr (value := fields n) v).eval env' := by
  apply Vector.ext
  intro i hi
  exact (Witgen.WitgenIR.getElem_eval_ofCompositeFExpr_fields v env i hi).trans
    ((cells i hi).trans (Witgen.WitgenIR.getElem_eval_ofCompositeFExpr_fields v env' i hi).symm)

private theorem singletonCongr {x : Witgen.FExpr (ZMod p)}
    (hx : x.eval { env := env } = x.eval { env := env' }) :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields 1) #v[x]).eval env =
      (Witgen.WitgenIR.ofCompositeFExpr (value := fields 1) #v[x]).eval env' := by
  rw [Witgen.WitgenIR.eval_ofCompositeFExpr_one, Witgen.WitgenIR.eval_ofCompositeFExpr_one, hx]

private theorem iteOneCongr {test yes no : Witgen.FExpr (ZMod p)}
    (ht : test.eval { env := env } = test.eval { env := env' })
    (hy : yes.eval { env := env } = yes.eval { env := env' })
    (hn : no.eval { env := env } = no.eval { env := env' }) :
    (Witgen.FExpr.ite (test =? (1 : ZMod p)) yes no).eval { env := env } =
      (Witgen.FExpr.ite (test =? (1 : ZMod p)) yes no).eval { env := env' } := by
  have hgate :
      (Witgen.BExpr.feq test (.const 1)).eval { env := env } = true ↔
      (Witgen.BExpr.feq test (.const 1)).eval { env := env' } = true := by
    simp only [Witgen.BExpr.eval_feq_iff, Witgen.FExpr.eval, ht]
  exact if_congr hgate hy hn

private theorem absU_congr {x : Witgen.U64Expr (ZMod p)}
    (h : x.eval { env := env } = x.eval { env := env' }) :
    (absU x).eval { env := env } = (absU x).eval { env := env' } := by
  simp only [absU, negU, circuit_norm, -Witgen.u64Wrap, h]

private theorem flattenCongr {M : TypeMap} [ProvableType M] {n : ℕ}
    (x : M (Witgen.FExpr (ZMod p))) (sz : size M = n)
    (h : Witgen.eval { env := env } x = Witgen.eval { env := env' } x) :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields n) ((toElements x).cast sz)).eval env =
      (Witgen.WitgenIR.ofCompositeFExpr (value := fields n) ((toElements x).cast sz)).eval env' := by
  subst n
  rw [Witgen.WitgenIR.eval_ofCompositeFExpr_fields, Witgen.WitgenIR.eval_ofCompositeFExpr_fields]
  exact (Witgen.toElements_eval { env := env } x).trans ((congrArg toElements h).trans
    (Witgen.toElements_eval { env := env' } x).symm)

end CalculusCongr

section SiteCongr

variable (env env' : ProverEnvironment (ZMod p))
variable (B C : Word (Expression (ZMod p))) (ir : Expression (ZMod p))
  (hB : ∀ (i : ℕ) (_ : i < 4),
    Expression.eval env.toEnvironment B[i] = Expression.eval env'.toEnvironment B[i])
  (hC : ∀ (i : ℕ) (_ : i < 4),
    Expression.eval env.toEnvironment C[i] = Expression.eval env'.toEnvironment C[i])
  (hir : Expression.eval env.toEnvironment ir = Expression.eval env'.toEnvironment ir)
  (hselectors : ∀ i (hi : i < 7), Expression.eval env.toEnvironment selectors[i] =
      Expression.eval env'.toEnvironment selectors[i])

include hB hC hselectors in
private theorem quotBitsCongr :
    (quotBitsU selectors (wordU B) (wordU C)).eval { env := env } =
      (quotBitsU selectors (wordU B) (wordU C)).eval { env := env' } :=
  quotBitsU_congr selectors env env' hselectors _ _
    (wordU_congr env env' B hB) (wordU_congr env env' C hC)

include hB hC hselectors in
private theorem remBitsCongr :
    (remBitsU selectors (wordU B) (wordU C)).eval { env := env } =
      (remBitsU selectors (wordU B) (wordU C)).eval { env := env' } :=
  remBitsU_congr selectors env env' hselectors _ _
    (wordU_congr env env' B hB) (wordU_congr env env' C hC)

include hB hC hselectors in
private theorem quotCompBitsCongr :
    (quotCompBitsU selectors (wordU B) (wordU C)).eval { env := env } =
      (quotCompBitsU selectors (wordU B) (wordU C)).eval { env := env' } := by
  have hq := quotBitsCongr selectors env env' B C hB hC hselectors
  simp only [quotCompBitsU, low32U, flagF, selectorF, circuit_norm, -Witgen.u64Wrap, hq, hselectors]

include hB hC hselectors in
private theorem remCompBitsCongr :
    (remCompBitsU selectors (wordU B) (wordU C)).eval { env := env } =
      (remCompBitsU selectors (wordU B) (wordU C)).eval { env := env' } := by
  have hr := remBitsCongr selectors env env' B C hB hC hselectors
  simp only [remCompBitsU, low32U, flagF, selectorF, circuit_norm, -Witgen.u64Wrap, hr, hselectors]

include hC hselectors in
private theorem compUCongr :
    (compU selectors (wordU C)).eval { env := env } =
      (compU selectors (wordU C)).eval { env := env' } := by
  have hw := wordU_congr env env' C hC
  simp only [compU, low32U, sext32U, flagF, selectorF, circuit_norm, -Witgen.u64Wrap,
    hw, hselectors]

include hB hC hselectors in
/-- Environment-locality of the `quotient_comp` site. -/
theorem quotCompCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (quotCompFE selectors B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (quotCompFE selectors B C)).eval env' :=
  fieldsCongr env env' (wordFOfU64_congr env env'
    (quotCompBitsCongr selectors env env' B C hB hC hselectors))

include hB hC hselectors in
/-- Environment-locality of the result-word site. -/
theorem aCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (aFE selectors B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (aFE selectors B C)).eval env' := by
  apply fieldsCongr env env'
  intro i hi
  have hq := wordFOfU64_congr env env' (quotBitsCongr selectors env env' B C hB hC hselectors) i hi
  have hr := wordFOfU64_congr env env' (remBitsCongr selectors env env' B C hB hC hselectors) i hi
  simp only [aFE, Vector.getElem_ofFn]
  refine iteOneCongr env env' ?_ hq (iteOneCongr env env' ?_ hr rfl) <;>
    simp only [flagF, selectorF, circuit_norm, hselectors]

include hC hselectors in
private theorem compFCongr (i : ℕ) (hi : i < 4) :
    ((compF selectors C)[i]).eval { env := env } =
      ((compF selectors C)[i]).eval { env := env' } := by
  interval_cases i <;>
    simp only [compF, flagF, selectorF, U16MSBOperation.populate_msbF, circuit_norm,
      -Witgen.u64Wrap, hC 0 (by decide), hC 1 (by decide), hC 2 (by decide), hC 3 (by decide), hselectors]

include hB hselectors in
/-- Environment-locality of the committed `b` operand site. -/
theorem bCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (compF selectors B)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (compF selectors B)).eval env' :=
  fieldsCongr env env' (compFCongr selectors env env' B hB hselectors)

include hC hselectors in
/-- Environment-locality of the committed `c` operand site. -/
theorem cCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (compF selectors C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (compF selectors C)).eval env' :=
  fieldsCongr env env' (compFCongr selectors env env' C hC hselectors)

include hB hir hselectors in
/-- Environment-locality of the flattened `is_overflow_b` struct site. -/
theorem ovbCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) ((toElements (ovbFE selectors ir B)).cast
        (show size Circuits.Types.IsEqualWordOperation = 11 from rfl))).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) ((toElements (ovbFE selectors ir B)).cast
        (show size Circuits.Types.IsEqualWordOperation = 11 from rfl))).eval env' := by
  refine flattenCongr env env' (ovbFE selectors ir B) rfl ?_
  refine Witgen.gateFE_congr _ _ _ _ ?_ (Witgen.iteFE_congr _ _ _ _ _ ?_
    (IsEqualWordOperation.populateFE_congr env env' _ _
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm, hB 0 (by decide), hB 1 (by decide)])
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm]))
    (IsEqualWordOperation.populateFE_congr env env' _ _
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm, hB 0 (by decide), hB 1 (by decide),
          hB 2 (by decide), hB 3 (by decide)])
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm]))) <;>
  (simp only [wSumF, flagF, selectorF, circuit_norm, hir, hselectors]; all_goals exact decide_eq_decide.mpr Iff.rfl)

include hC hir hselectors in
/-- Environment-locality of the flattened `is_overflow_c` struct site. -/
theorem ovcCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) ((toElements (ovcFE selectors ir C)).cast
        (show size Circuits.Types.IsEqualWordOperation = 11 from rfl))).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) ((toElements (ovcFE selectors ir C)).cast
        (show size Circuits.Types.IsEqualWordOperation = 11 from rfl))).eval env' := by
  refine flattenCongr env env' (ovcFE selectors ir C) rfl ?_
  refine Witgen.gateFE_congr _ _ _ _ ?_ (Witgen.iteFE_congr _ _ _ _ _ ?_
    (IsEqualWordOperation.populateFE_congr env env' _ _
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm, hC 0 (by decide), hC 1 (by decide)])
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm]))
    (IsEqualWordOperation.populateFE_congr env env' _ _
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm, hC 0 (by decide), hC 1 (by decide),
          hC 2 (by decide), hC 3 (by decide)])
      (by intro i hi; interval_cases i <;>
        simp only [circuit_norm]))) <;>
  (simp only [wSumF, flagF, selectorF, circuit_norm, hir, hselectors]; all_goals exact decide_eq_decide.mpr Iff.rfl)

/-- A result cell selected from the overflow struct is the same gated dispatch on
the two corresponding comparison cells. -/
private theorem gateIteCell {M : TypeMap} [ProvableType M]
    (active choice : Witgen.BExpr (ZMod p)) (x y : M (Witgen.FExpr (ZMod p)))
    (i : ℕ) (hi : i < size M) :
    (toElements (Witgen.gateFE active (Witgen.iteFE choice x y)))[i] =
      Witgen.FExpr.ite active (.ite choice (toElements x)[i] (toElements y)[i]) (.const 0) := by
  simp only [Witgen.gateFE, Witgen.iteFE, ProvableType.toElements_fromElements,
    Vector.getElem_map, Vector.getElem_zip]

include hB hir hselectors in
private theorem ovbResCongr :
    Witgen.FExpr.eval { env := env } (ovbResFE selectors ir B)
      = Witgen.FExpr.eval { env := env' } (ovbResFE selectors ir B) := by
  have cell := Witgen.cell_congr_of_ofCompositeFExpr_congr
    (ovbCongr selectors env env' B ir hB hir hselectors) 10 (by decide)
  simp only [ovbFE, Vector.getElem_cast, gateIteCell] at cell
  exact cell

include hC hir hselectors in
private theorem ovcResCongr :
    Witgen.FExpr.eval { env := env } (ovcResFE selectors ir C)
      = Witgen.FExpr.eval { env := env' } (ovcResFE selectors ir C) := by
  have cell := Witgen.cell_congr_of_ofCompositeFExpr_congr
    (ovcCongr selectors env env' C ir hC hir hselectors) 10 (by decide)
  simp only [ovcFE, Vector.getElem_cast, gateIteCell] at cell
  exact cell

include hselectors in
private theorem wSumCongr :
    (wSumF selectors).eval { env := env } = (wSumF selectors).eval { env := env' } := by
  simp only [wSumF, flagF, selectorF, circuit_norm, hselectors]

include hselectors in
private theorem signedSumCongr :
    (signedSumF selectors).eval { env := env } = (signedSumF selectors).eval { env := env' } := by
  simp only [signedSumF, flagF, selectorF, circuit_norm, hselectors]

include hB hselectors in
private theorem operandMsbCongr :
    (bMsbFE selectors B).eval { env := env } = (bMsbFE selectors B).eval { env := env' } :=
  iteOneCongr env env' (wSumCongr selectors env env' hselectors)
    (U16MSBOperation.populate_msbF_congr { env := env } { env := env' } (.expr B[1]) (hB 1 (by decide)))
    (U16MSBOperation.populate_msbF_congr { env := env } { env := env' } (.expr B[3]) (hB 3 (by decide)))

include hB hC hselectors in
private theorem remMsbCellCongr :
    (remMsbFE selectors B C).eval { env := env } = (remMsbFE selectors B C).eval { env := env' } := by
  have hr := wordFOfU64_congr env env' (remBitsCongr selectors env env' B C hB hC hselectors)
  exact iteOneCongr env env' (wSumCongr selectors env env' hselectors)
    (U16MSBOperation.populate_msbF_congr { env := env } { env := env' } _ (hr 1 (by decide)))
    (U16MSBOperation.populate_msbF_congr { env := env } { env := env' } _ (hr 3 (by decide)))

include hC hselectors in
private theorem cNegCongr :
    (cNegFE selectors C).eval { env := env } = (cNegFE selectors C).eval { env := env' } := by
  have hm : (cMsbFE selectors C).eval { env := env } = (cMsbFE selectors C).eval { env := env' } :=
    operandMsbCongr selectors env env' C hC hselectors
  simp only [cNegFE, circuit_norm, signedSumCongr selectors env env' hselectors, hm]

include hB hC hselectors in
private theorem remNegCongr :
    (remNegFE selectors B C).eval { env := env } = (remNegFE selectors B C).eval { env := env' } := by
  simp only [remNegFE, circuit_norm, signedSumCongr selectors env env' hselectors,
    remMsbCellCongr selectors env env' B C hB hC hselectors]

include hB hC hir hselectors in
/-- Environment-locality of the `scal` site. -/
theorem scalCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (scalFE selectors ir B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (scalFE selectors ir B C)).eval env' := by
  have hovb := ovbResCongr selectors env env' B ir hB hir hselectors
  have hovc := ovcResCongr selectors env env' C ir hC hir hselectors
  have hb := operandMsbCongr selectors env env' B hB hselectors
  have hc := cNegCongr selectors env env' C hC hselectors
  have hr := remNegCongr selectors env env' B C hB hC hselectors
  have hw := wSumCongr selectors env env' hselectors
  have hs := signedSumCongr selectors env env' hselectors
  apply fieldsCongr env env'
  intro i hi
  interval_cases i <;>
    simp only [scalFE, isOverflowFE, bNegFE, circuit_norm, hovb, hovc, hb, hc, hr, hw, hs, hir]

include hB hC hselectors in
/-- Environment-locality of the committed-operand product arguments (the product and carry programs' two
`u64` inputs, congruence-instantiated once). -/
private theorem productArgsCongr :
    (quotCompBitsU selectors (wordU B) (wordU C)).eval { env := env }
        = (quotCompBitsU selectors (wordU B) (wordU C)).eval { env := env' }
      ∧ (compU selectors (wordU C)).eval { env := env } = (compU selectors (wordU C)).eval { env := env' } :=
  ⟨quotCompBitsCongr selectors env env' B C hB hC hselectors,
    compUCongr selectors env env' C hC hselectors⟩

include hB hC hselectors in
/-- Environment-locality of the shared product-limb program. -/
theorem ctqCongr :
    ((ctqProgram selectors B C).toIRLiteral (value := fields 8)).eval env
      = ((ctqProgram selectors B C).toIRLiteral (value := fields 8)).eval env' := by
  have hargs := productArgsCongr selectors env env' B C hB hC hselectors
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg (toElements (M := fields 8))
  apply Vector.ext
  intro i hi
  rw [ctqProgram_eval_limb, (ctqProgram_eval_limb selectors)]
  simp only [ctqLimbF, circuit_norm, -Witgen.u64Wrap]
  exact congrArg (fun u : UInt64 => (u.toNat : ZMod p))
    ((ctqLimbU_congr selectors) { env := env } { env := env' } _ _ _ _ hargs.1 hargs.2 hselectors i)

include hC hselectors in
/-- Environment-locality of the `is_c_0` site. -/
theorem isC0Congr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (isC0FE selectors C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (isC0FE selectors C)).eval env' :=
  flattenCongr env env' (IsZeroWordOperation.populateFE (compF selectors C)) rfl
    (IsZeroWordOperation.populateFE_congr env env' _ (compFCongr selectors env env' C hC hselectors))

include hC hselectors in
private theorem absCCellCongr (i : ℕ) (hi : i < 4) :
    ((absCFE selectors C)[i]).eval { env := env } = ((absCFE selectors C)[i]).eval { env := env' } := by
  simp only [absCFE, Vector.getElem_ofFn]
  exact iteOneCongr env env' (signedSumCongr selectors env env' hselectors)
    (wordFOfU64_congr env env' (absU_congr env env' (compUCongr selectors env env' C hC hselectors)) i hi)
    (compFCongr selectors env env' C hC hselectors i hi)

include hC hselectors in
/-- Environment-locality of the `abs_c` site. -/
theorem absCCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (absCFE selectors C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (absCFE selectors C)).eval env' :=
  fieldsCongr env env' (absCCellCongr selectors env env' C hC hselectors)

include hB hC hselectors in
/-- Cell-level environment-locality of `abs_remainder` (feeds `scanF_congr`). -/
private theorem absRemCellCongr :
    ∀ (j : ℕ) (_ : j < 4),
      Witgen.FExpr.eval { env := env } (absRemFE selectors B C)[j]
        = Witgen.FExpr.eval { env := env' } (absRemFE selectors B C)[j] := by
  intro i hi
  have hr := remBitsCongr selectors env env' B C hB hC hselectors
  have hrc := remCompBitsCongr selectors env env' B C hB hC hselectors
  simp only [absRemFE, Vector.getElem_ofFn]
  exact iteOneCongr env env' (signedSumCongr selectors env env' hselectors)
    (wordFOfU64_congr env env' (absU_congr env env' hr) i hi)
    (wordFOfU64_congr env env' hrc i hi)

include hB hC hselectors in
/-- Environment-locality of the `abs_remainder` site. -/
theorem absRemCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (absRemFE selectors B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (absRemFE selectors B C)).eval env' :=
  fieldsCongr env env' (absRemCellCongr selectors env env' B C hB hC hselectors)

include hB hC hselectors in
/-- Environment-locality of the `remainder_comp` site. -/
theorem remCompCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (remCompFE selectors B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (remCompFE selectors B C)).eval env' :=
  fieldsCongr env env' (wordFOfU64_congr env env'
    (remCompBitsCongr selectors env env' B C hB hC hselectors))

include hC hselectors in
/-- Cell-level environment-locality of `max_abs_c_or_1` (feeds `scanF_congr`). -/
private theorem maxAbsCellCongr :
    ∀ (j : ℕ) (_ : j < 4),
      Witgen.FExpr.eval { env := env } (maxAbsFE selectors C)[j]
        = Witgen.FExpr.eval { env := env' } (maxAbsFE selectors C)[j] := by
  have hc := compUCongr selectors env env' C hC hselectors
  have hu : (absCU selectors C).eval { env := env } = (absCU selectors C).eval { env := env' } := by
    simp only [absCU, circuit_norm, signedSumCongr selectors env env' hselectors, absU_congr env env' hc, hc]
  have ha := absCCellCongr selectors env env' C hC hselectors
  intro j hj
  interval_cases j <;>
    simp only [maxAbsFE, circuit_norm, -Witgen.u64Wrap, hu, ha]

include hC hselectors in
/-- Environment-locality of the `max_abs_c_or_1` site. -/
theorem maxAbsCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (maxAbsFE selectors C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (maxAbsFE selectors C)).eval env' :=
  fieldsCongr env env' (maxAbsCellCongr selectors env env' C hC hselectors)

include hC hir hselectors in
/-- Environment-locality of the `c_neg_operation` site. -/
theorem wCnegCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (wCnegFE selectors ir C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (wCnegFE selectors ir C)).eval env' := by
  apply fieldsCongr env env'
  intro i hi
  simp only [wCnegFE, Vector.getElem_ofFn]
  refine iteOneCongr env env' ?_ ?_ rfl
  · simp only [circuit_norm, cNegCongr selectors env env' C hC hselectors, hir]
  · exact AddOperation.populateFW_congr { env := env } { env := env' } _ _
      (compFCongr selectors env env' C hC hselectors)
      (absCCellCongr selectors env env' C hC hselectors) i hi

include hC hir hselectors in
/-- Environment-locality of the remainder-check gate cell. -/
private theorem ltGateCongr :
    Witgen.FExpr.eval { env := env } (ltGateFE selectors ir C)
      = Witgen.FExpr.eval { env := env' } (ltGateFE selectors ir C) := by
  have hz := IsZeroWordOperation.populateFE_congr env env' (compF selectors C)
    (compFCongr selectors env env' C hC hselectors)
  simp only [ltGateFE, circuit_norm, hir, hz]

include hB hC hir hselectors in
/-- Environment-locality of the `misc` site. -/
theorem miscCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (miscFE selectors ir B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (miscFE selectors ir B C)).eval env' := by
  have hc := cNegCongr selectors env env' C hC hselectors
  have hr := remNegCongr selectors env env' B C hB hC hselectors
  have hgate := ltGateCongr selectors env env' C ir hC hir hselectors
  apply fieldsCongr env env'
  intro i hi
  interval_cases i <;> simp only [miscFE, circuit_norm, hc, hr, hgate, hir]

include hB hC hir hselectors in
/-- Environment-locality of the shared `clProgram` witness site. -/
theorem clCongr :
    ((clProgram selectors ir B C).toIRLiteral (value := fields 2)).eval env
      = ((clProgram selectors ir B C).toIRLiteral (value := fields 2)).eval env' := by
  have hgate := ltGateCongr selectors env env' C ir hC hir hselectors
  have hscan := LtOperationUnsigned.scanF_congr { env := env } { env := env' }
    (absRemFE selectors B C) (maxAbsFE selectors C)
    (absRemCellCongr selectors env env' B C hB hC hselectors)
    (maxAbsCellCongr selectors env env' C hC hselectors)
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg (toElements (M := fields 2))
  apply Vector.ext
  intro i hi
  rw [clProgram_eval_limb, (clProgram_eval_limb selectors), hgate, hscan.1 ⟨i, hi⟩]

include hB hC hir hselectors in
/-- Environment-locality of the shared `ltfProgram` witness site. -/
theorem ltfCongr :
    ((ltfProgram selectors ir B C).toIRLiteral (value := fields 4)).eval env
      = ((ltfProgram selectors ir B C).toIRLiteral (value := fields 4)).eval env' := by
  have hgate := ltGateCongr selectors env env' C ir hC hir hselectors
  have hscan := LtOperationUnsigned.scanF_congr { env := env } { env := env' }
    (absRemFE selectors B C) (maxAbsFE selectors C)
    (absRemCellCongr selectors env env' B C hB hC hselectors)
    (maxAbsCellCongr selectors env env' C hC hselectors)
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg (toElements (M := fields 4))
  apply Vector.ext
  intro i hi
  rw [ltfProgram_eval_limb, (ltfProgram_eval_limb selectors), hgate, hscan.2.1 ⟨i, hi⟩]

include hB hC hir hselectors in
/-- Environment-locality of the shared `neiProgram` witness site. -/
theorem neiCongr :
    ((neiProgram selectors ir B C).toIRLiteral (value := fields 1)).eval env
      = ((neiProgram selectors ir B C).toIRLiteral (value := fields 1)).eval env' := by
  have hgate := ltGateCongr selectors env env' C ir hC hir hselectors
  have hscan := LtOperationUnsigned.scanF_congr { env := env } { env := env' }
    (absRemFE selectors B C) (maxAbsFE selectors C)
    (absRemCellCongr selectors env env' B C hB hC hselectors)
    (maxAbsCellCongr selectors env env' C hC hselectors)
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg (toElements (M := fields 1))
  apply Vector.ext
  intro i hi
  rw [neiProgram_eval_limb, (neiProgram_eval_limb selectors), hgate, hscan.2.2.1]

include hB hC hir hselectors in
/-- Environment-locality of the shared `bitProgram` witness site. -/
theorem bitCongr :
    ((bitProgram selectors ir B C).toIRLiteral (value := fields 1)).eval env
      = ((bitProgram selectors ir B C).toIRLiteral (value := fields 1)).eval env' := by
  have hgate := ltGateCongr selectors env env' C ir hC hir hselectors
  have hscan := LtOperationUnsigned.scanF_congr { env := env } { env := env' }
    (absRemFE selectors B C) (maxAbsFE selectors C)
    (absRemCellCongr selectors env env' B C hB hC hselectors)
    (maxAbsCellCongr selectors env env' C hC hselectors)
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg (toElements (M := fields 1))
  apply Vector.ext
  intro i hi
  rw [bitProgram_eval_limb, (bitProgram_eval_limb selectors), hgate, hscan.2.2.2]

include hB hC hselectors in
/-- Environment-locality of the `remainder` site. -/
theorem remCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (remFE selectors B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (remFE selectors B C)).eval env' :=
  fieldsCongr env env' (wordFOfU64_congr env env'
    (remBitsCongr selectors env env' B C hB hC hselectors))

include hB hC hir hselectors in
/-- The shared negation word reads only its input operands, gate and selectors. -/
theorem wRnegCongr :
    ((wRnegProgram selectors ir B C).toIRLiteral (value := fields 4)).eval env
      = ((wRnegProgram selectors ir B C).toIRLiteral (value := fields 4)).eval env' := by
  have hgate := congrArg₂ (· * ·) (remNegCongr selectors env env' B C hB hC hselectors) hir
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg (toElements (M := fields 4))
  apply Vector.ext
  intro i hi
  have hadd := AddOperation.populateFW_congr { env := env } { env := env' }
    (remFE selectors B C) (absRemFE selectors B C)
    (Witgen.cell_congr_of_ofCompositeFExpr_congr (remCongr selectors env env' B C hB hC hselectors))
    (absRemCellCongr selectors env env' B C hB hC hselectors) i hi
  rw [wRnegProgram_eval_limb, (wRnegProgram_eval_limb selectors), hgate, hadd]

include hB hC hselectors in
/-- Environment-locality of the `quotient` site. -/
theorem quotCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (quotFE selectors B C)).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (quotFE selectors B C)).eval env' :=
  fieldsCongr env env' (wordFOfU64_congr env env'
    (quotBitsCongr selectors env env' B C hB hC hselectors))

include hB hselectors in
/-- Environment-locality of the `b_msb` cell site. -/
theorem bMsbCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[bMsbFE selectors B])).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[bMsbFE selectors B])).eval env' :=
  singletonCongr env env' (operandMsbCongr selectors env env' B hB hselectors)

include hC hselectors in
/-- Environment-locality of the `c_msb` cell site. -/
theorem cMsbCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[cMsbFE selectors C])).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[cMsbFE selectors C])).eval env' :=
  singletonCongr env env' (operandMsbCongr selectors env env' C hC hselectors)

include hB hC hselectors in
/-- Environment-locality of the `rem_msb` cell site. -/
theorem remMsbCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[remMsbFE selectors B C])).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[remMsbFE selectors B C])).eval env' :=
  singletonCongr env env' (remMsbCellCongr selectors env env' B C hB hC hselectors)

include hB hC hselectors in
/-- Environment-locality of the `quot_msb` cell site. -/
theorem quotMsbCongr :
    (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[quotMsbFE selectors B C])).eval env
      = (Witgen.WitgenIR.ofCompositeFExpr (value := fields _) (#v[quotMsbFE selectors B C])).eval env' := by
  have hq := wordFOfU64_congr env env' (quotBitsCongr selectors env env' B C hB hC hselectors)
  exact singletonCongr env env' (iteOneCongr env env' (no := 0)
    (wSumCongr selectors env env' hselectors)
    (U16MSBOperation.populate_msbF_congr { env := env } { env := env' } _ (hq 1 (by decide))) rfl)

include hB hC hir hselectors in
/-- Both shared multiplication programs depend only on the input operands, gate and selectors. -/
theorem mulProgramCongr (upper : Bool) :
    (mulProgram selectors ir B C upper).toIRLiteral.eval env
      = (mulProgram selectors ir B C upper).toIRLiteral.eval env' := by
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg toElements
  rw [mulProgram_eval, (mulProgram_eval selectors)]
  have hq := Witgen.cell_congr_of_ofCompositeFExpr_congr
    (quotCompCongr selectors env env' B C hB hC hselectors)
  have hc := Witgen.cell_congr_of_ofCompositeFExpr_congr (cCongr selectors env env' C hC hselectors)
  refine Witgen.gateFE_congr _ _ _ _ ?_
    (MulOperation.populateFEW_congr { env := env } { env := env' }
      _ _ _ _ _ hq hc ?_ rfl rfl)
  · cases upper <;>
      simp only [longSumF, flagF, selectorF, circuit_norm, -Witgen.u64Wrap, hir, hselectors]
    · exact decide_eq_decide.mpr Iff.rfl
    · congr 1
      exact decide_eq_decide.mpr Iff.rfl
  · cases upper <;> simp only [flagF, selectorF, circuit_norm, -Witgen.u64Wrap, hselectors]

include hB hC hselectors in
/-- Environment-locality of the shared carry program. -/
theorem carryCongr :
    ((carryProgram selectors B C).toIRLiteral (value := fields 8)).eval env
      = ((carryProgram selectors B C).toIRLiteral (value := fields 8)).eval env' := by
  have hargs := productArgsCongr selectors env env' B C hB hC hselectors
  have hr := Witgen.cell_congr_of_ofCompositeFExpr_congr
    (remCompCongr selectors env env' B C hB hC hselectors)
  have hs := remNegCongr selectors env env' B C hB hC hselectors
  have hch := (carryChainU_congr selectors) { env := env } { env := env' } _ _ _ _ _ _ _ _
    hargs.1 hargs.2 hr hs hselectors
  rw [Witgen.M.eval_toIRLiteral, Witgen.M.eval_toIRLiteral]
  apply congrArg (toElements (M := fields 8))
  apply Vector.ext
  intro i hi
  rw [carryProgram_eval_limb, (carryProgram_eval_limb selectors), hch]

end SiteCongr

end SP1Clean.DivRemChip
