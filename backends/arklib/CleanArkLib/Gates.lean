module

public import CleanArkLib.Table
import Clean.Circuit.Foundations
import ToClean.Circuit.WitnessGeneration

/-! # Local polynomial equations for a bundled assertion

An arithmetic Clean assertion may share its input cells with several tables.
Only its local witnesses need fresh space. The setup checks that no lookup
or interaction would be lost by retaining just the polynomial equations.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Gates

open Circuit Air.Flat

variable {F : Type} [FiniteField F] {I : TypeMap} [ProvableType I]
  (c : FormalAssertion F I)

/-- Generate the equations from the assertion and its input type alone. -/
abbrev ops : Operations F :=
  (c.main (varFromOffset I 0)).operations (size I)

/-- This assertion can be installed independently of the other ledgers. -/
def Local : Prop := (ops c).lookups = [] ∧ (ops c).interactions = []

/-- Every local field is in the declared witness range. The caller provides the
typed prefix, so there is no second copy of those cells to constrain. -/
def Holds (x : I F) (aux : Vector F (ops c).localLength) : Prop :=
  ∀ e ∈ (ops c).constraints, value ((toElements x).toArray ++ aux.toArray) e = 0

/-- Discharge the input equations directly from the fixed prefix. -/
private theorem read (x : I F) (aux : Array F) :
    eval (Environment.fromArray ((toElements x).toArray ++ aux) (.empty F))
      (varFromOffset I 0 : Var I F) = x := by
  apply EnsembleWiring.eval_input
  intro i hi
  have small : i < (toElements x).toArray.size := by simpa using hi
  change (((toElements x).toArray ++ aux)[0 + i]?).getD 0 = (toElements x).toList[i]
  simp [Array.getElem?_append_left small, Array.getElem?_eq_getElem small]

/-- Polynomial equations on an arbitrary suffix suffice for the assertion. -/
theorem sound (closed : Local c) (x : I F) (assumed : c.Assumptions x)
    (aux : Vector F (ops c).localLength) (ok : Holds c x aux) : c.Spec x := by
  let env := Environment.fromArray ((toElements x).toArray ++ aux.toArray) (.empty F)
  apply (c.spec_of_constraintsHold (size I) env (varFromOffset I 0) x (read ..) assumed ?_ ?_).1
  · change (ops c).ConstraintsHold env
    refine ⟨?_, by simp [closed.1]⟩
    simpa only [Holds, value_eq] using ok
  · change (ops c).FullGuarantees env
    simp [Operations.FullGuarantees, closed.2]

/-- The auxiliary suffix is determined by the assertion input. Reconstructing it
keeps these local variables out of the committed opening. -/
def witness (x : I F) : Vector F (ops c).localLength :=
  let input := (toElements x).toArray
  let circuit := c.main (varFromOffset I 0)
  let out := circuit.witgen (.empty F) (.empty F) input
  ⟨out.extract input.size out.size, by
    have n : input.size = size I := Vector.size_toArray ..
    have len : out.size = input.size + (ops c).localLength := by
      rw [show out.size = input.size + (circuit.operations input.size).localLength from Circuit.size_witgen .., n]
    simp only [Array.size_extract, len]
    omega⟩

/-- Running Clean's generator supplies the actual satisfying suffix. -/
theorem witness_holds (x : I F) (assumed : c.Assumptions x) (ok : c.Spec x) :
    Holds c x (witness c x) := by
  let input := (toElements x).toArray
  let circuit := c.main (varFromOffset I 0)
  let out := circuit.witgen (.empty F) (.empty F) input
  have n : input.size = size I := Vector.size_toArray ..
  have len : out.size = input.size + (ops c).localLength := by
    rw [show out.size = input.size + (circuit.operations input.size).localLength from Circuit.size_witgen .., n]
  have part : out.extract 0 input.size = input := by
    apply Array.ext
    · simp only [Array.size_extract, len]; omega
    · intro i _ hi
      simp only [Array.getElem_extract, Nat.zero_add]
      have keep := circuit.getElem?_witgen_of_lt (.empty F) (.empty F) hi
      change out[i]?.getD 0 = input[i] at keep
      rwa [Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some] at keep
  let aux := out.extract input.size out.size
  have same : input ++ aux = out := by
    change input ++ out.extract input.size out.size = _
    conv => lhs; arg 1; rw [← part]
    rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
      Nat.max_eq_right (show input.size ≤ out.size by omega), Array.extract_size]
  change ∀ e ∈ (ops c).constraints, value (input ++ aux) e = 0
  rw [same, value_eq]
  have valid := (c.constraintsHold_of_usesLocalWitnesses (size I)
    (c.proverEnvironment x (.empty F) (.empty F)) (varFromOffset I 0) x
    (c.eval_proverEnvironment ..) assumed (c.proverEnvironment_usesLocalWitnesses ..) ok).1
  change (ops c).ConstraintsHold (circuit.proverEnvironment (.empty F) (.empty F) input.toList) at valid
  rw [← Circuit.witgen_proverEnvironment] at valid
  exact valid.1

/-- A satisfying suffix exists whenever the semantic specification holds. -/
theorem complete (x : I F) (assumed : c.Assumptions x) (ok : c.Spec x) :
    ∃ aux, Holds c x aux :=
  ⟨_, witness_holds c x assumed ok⟩

/-- Evaluate every local polynomial on the original input and generated suffix.
This check makes no calls to the prover and reads no external ledgers. -/
def check (x : I F) : Bool :=
  let env := Environment.fromArray ((toElements x).toArray ++ (witness c x).toArray) (.empty F)
  (ops c).constraints.all fun e => decide (e.eval env = 0)

theorem check_iff (closed : Local c) (x : I F) (assumed : c.Assumptions x) :
    check c x = true ↔ c.Spec x := by
  have evaluated : check c x = true ↔ Holds c x (witness c x) := by
    simp only [check, Holds, List.all_eq_true, decide_eq_true_eq, value_eq]
  exact evaluated.trans ⟨sound c closed x assumed _, witness_holds c x assumed⟩

/-- Exact elimination of the local witnesses for every typed input. -/
theorem exists_iff (closed : Local c) (x : I F) (assumed : c.Assumptions x) :
    (∃ aux, Holds c x aux) ↔ c.Spec x :=
  ⟨fun ⟨aux, ok⟩ => sound c closed x assumed aux ok, complete c x assumed⟩

end CleanArkLib.TableSystem.Gates
