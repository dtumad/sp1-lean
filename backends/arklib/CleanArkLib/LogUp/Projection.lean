module

public import ArkLib.Interactive.Choreo.Composition
public import ArkLib.Interactive.Choreo.Projection

/-! # Transport of the prover projection across virtual oracle maps

ArkLib gives this transport law for evaluations and joint runs. The
prover strategy itself also commutes with a change of input oracles,
including when the script is followed by a continuation. These laws
let a dense prover replace the formal oracle after each challenge.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Interactive Interaction OracleComp Choreo

/-- The prover in the transported scope makes exactly the same moves as
the prover given the image of the new oracle data. -/
theorem prover_mapBundle : {mode : Mode} → {c c' : OracleScope} → {Out : OracleBundle} →
    {P Q X : Type} → {p : mode.Tree} → (s : Choreo mode c Out P Q X p) →
    (m : OracleMap c'.bundle c.bundle) → (w : P) → (d : c'.bundle.Data) →
    (s.mapBundle m).toProverStrategy w d = s.toProverStrategy w (m.f d)
  | _, _, _, _, _, _, _, _, .finish _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy, VerifierComp.eval_mapBundle, OracleMap.comp,
        Function.comp_apply]
  | .plain, _, _, _, _, _, _, _, .send _ _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy]
      exact bind_congr fun _ => by rw [prover_mapBundle]
  | .oracle, _, _, _, _, _, _, _, .send _ _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy]
      exact bind_congr fun _ => by rw [prover_mapBundle]
  | .oracle, _, _, _, _, _, _, _, .sendOracle _ _ _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy]
      exact bind_congr fun _ => by rw [prover_mapBundle]; rfl
  | .plain, _, _, _, _, _, _, _, .challenge _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy, prover_mapBundle]
  | .oracle, _, _, _, _, _, _, _, .challenge _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy, prover_mapBundle]
  | _, _, _, _, _, _, _, _, .proverUpdate _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy, prover_mapBundle]
  | _, _, _, _, _, _, _, _, .verifierRun _ _, _, _, _ => by
      simp only [mapBundle, toProverStrategy, VerifierComp.eval_mapBundle, prover_mapBundle]

/-- Transport the first stage of a composed prover without changing its
continuation. This also covers a Sumcheck loop followed by a final check. -/
theorem prover_mapBundle_bindPath : {mode : Mode} → {c c' : OracleScope} →
    {Mid Out : OracleBundle} → {P Q R X Y : Type} → {p : mode.Tree} →
    {q : PFunctor.FreeM.Path p → mode.Tree} →
    (s : Choreo mode c Mid P Q X p) → (next : ∀ path, X → Choreo mode (.base Mid) Out Q R Y (q path)) →
    (m : OracleMap c'.bundle c.bundle) → (w : P) → (d : c'.bundle.Data) →
    ((s.mapBundle m).bindPath next).toProverStrategy w d =
      (s.bindPath next).toProverStrategy w (m.f d)
  | _, _, _, _, _, _, _, _, _, _, _, _, .finish _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy, VerifierComp.eval_mapBundle,
        prover_mapBundle, OracleMap.comp, Function.comp_apply]
  | .plain, _, _, _, _, _, _, _, _, _, _, _, .send _ _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy]
      exact bind_congr fun _ => by rw [prover_mapBundle_bindPath]
  | .oracle, _, _, _, _, _, _, _, _, _, _, _, .send _ _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy]
      exact bind_congr fun _ => by rw [prover_mapBundle_bindPath]
  | .oracle, _, _, _, _, _, _, _, _, _, _, _, .sendOracle _ _ _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy]
      exact bind_congr fun _ => by rw [prover_mapBundle_bindPath]; rfl
  | .plain, _, _, _, _, _, _, _, _, _, _, _, .challenge _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy, prover_mapBundle_bindPath]
  | .oracle, _, _, _, _, _, _, _, _, _, _, _, .challenge _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy, prover_mapBundle_bindPath]
  | _, _, _, _, _, _, _, _, _, _, _, _, .proverUpdate _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy, prover_mapBundle_bindPath]
  | _, _, _, _, _, _, _, _, _, _, _, _, .verifierRun _ _, _, _, _, _ => by
      simp only [bindPath, mapBundle, toProverStrategy, VerifierComp.eval_mapBundle,
        prover_mapBundle_bindPath]

end CleanArkLib.LogUp
