module

public import ArkLib.Commitments.Ordinary.Basic
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.CryptoFoundations.HashCommitment

/-! # Challenge checks on computationally bound data

An adversary sends a commitment, receives fresh public randomness, then opens a
message of its choice. Replaying its continuation twice gives either two valid
openings to distinct messages or a check against a message fixed by the first
opening. The latter event is bounded by the error of the underlying challenge
test. Only the public commitment and prover state are shared between the runs.
-/

@[expose] public section

namespace CleanArkLib.CommittedCheck
open OracleComp CommitmentScheme
open scoped ENNReal

variable {PP M C D S R : Type}

/-- Full disclosure as a perfectly binding reference scheme. The commitment is the
entire message and there is no decommitment data. This scheme provides no privacy. -/
def disclose (M : Type) [DecidableEq M] : CommitmentScheme Unit M M Unit where
  setup := pure ()
  commit _ m := pure (m, ())
  verify _ m c _ := decide (m = c)

theorem disclose_correct (M : Type) [DecidableEq M] : (disclose M).PerfectlyCorrect := by
  simp [PerfectlyCorrect, disclose]

/-- Two verified openings to a disclosed message must agree. -/
theorem disclose_binding [DecidableEq M] (a : BindingAdversary Unit M M Unit) :
    (disclose M).bindingAdvantage a = 0 := by
  rw [bindingAdvantage, ← prEvent_eq_evalDist_singleton]
  simp only [bindingExperiment, disclose, pure_bind, bind_pure_comp, prEvent_map]
  apply prEvent_eq_zero_of_forall_not
  rintro ⟨c, m, _, n, _⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact fun h => h.1.1 (h.1.2.trans h.2.symm)

/-- The first phase sends the commitment and retains the state needed to answer.
The second phase receives both the commitment and the fresh verifier challenge. -/
structure Prover (PP M C D S R : Type) where
  commit : PP → ProbComp (C × S)
  answer : PP → C → S → R → ProbComp (M × D)

/-- One challenge together with the opened message, its decommitment and the verifier's verdict. -/
structure Response (R M D : Type) where
  challenge : R
  message : M
  opening : D
  verified : Bool

variable (cs : CommitmentScheme PP M C D) (a : Prover PP M C D S R) (draw : ProbComp R)

/-- Sample the public parameters and obtain the prover's first message. -/
def start : ProbComp (PP × C × S) := do
  let pp ← cs.setup
  return (pp, ← a.commit pp)

/-- Fresh verifier randomness and fresh prover coins after the first message. -/
def resume (s : PP × C × S) : ProbComp (Response R M D) := do
  let r ← draw
  let md ← a.answer s.1 s.2.1 s.2.2 r
  return ⟨r, md.1, md.2, cs.verify s.1 md.1 s.2.1 md.2⟩

/-- The honest prover commits to the given message and retains its opening. -/
def honest (m : M) : Prover PP M C D D R where
  commit pp := cs.commit pp m
  answer _ _ d _ := pure (m, d)

/-- For a perfectly correct commitment, the honest prover opens its original
message and passes every challenge check satisfied by that message. -/
theorem honest_perfectCompleteness (correct : cs.PerfectlyCorrect) (m : M) (accept : M → R → Prop)
    (good : ∀ r, accept m r) :
    let h := honest (R := R) cs m
    Pr{let o ← start cs h >>= resume cs h draw}[o.verified = true ∧ o.message = m ∧ accept o.message o.challenge] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro o ho
  simp only [start, resume, honest, bind_assoc, bind_pure_comp, bind_map_left, map_pure,
    mem_support_bind_iff, support_map, Set.mem_image, Prod.exists] at ho
  obtain ⟨pp, hpp, c, d, hcd, r, _, rfl⟩ := ho
  exact ⟨correct pp hpp m (c, d) hcd, rfl, good r⟩

/-- False acceptance refers to the very message that passes opening verification. -/
def Wins (valid : M → Prop) (accept : M → R → Prop) (o : Response R M D) : Prop :=
  o.verified = true ∧ ¬ valid o.message ∧ accept o.message o.challenge

/-- Real interactive probability with the usual commitment setup. -/
noncomputable def falseAcceptance (valid : M → Prop) (accept : M → R → Prop) : ℝ≥0∞ :=
  Pr{let o ← start cs a >>= resume cs a draw}[Wins valid accept o]

/-- Two independent continuations from the same commitment. -/
def pairRun (s : PP × C × S) : ProbComp (Response R M D × Response R M D) := do
  let l ← resume cs a draw s
  return (l, ← resume cs a draw s)

/-- The named binding adversary forwards the two openings obtained by restarting
from the same post-commit prover state with independently sampled challenges. -/
def bindingProver : BindingAdversary PP M C D := fun pp => do
  let first ← a.commit pp
  let (l, r) ← pairRun cs a draw (pp, first)
  return (first.1, l.message, l.opening, r.message, r.opening)

private def collision [DecidableEq M] (p : Response R M D × Response R M D) : Bool :=
  decide (p.1.message ≠ p.2.message) && p.1.verified && p.2.verified

private theorem collision_eq [DecidableEq M] :
    Pr{let p ← start cs a >>= pairRun cs a draw}[collision p = true] =
      bindingAdvantage cs (bindingProver cs a draw) := by
  rw [bindingAdvantage, ← prEvent_eq_evalDist_singleton]
  have programs : collision <$> (start cs a >>= pairRun cs a draw) =
      cs.bindingExperiment (bindingProver cs a draw) := by
    simp [start, pairRun, resume, collision, bindingExperiment, bindingProver, map_bind, bind_assoc,
      bind_pure_comp]
  rw [← programs, prEvent_map]

variable (valid : M → Prop) (accept : M → R → Prop) {ε : ℝ≥0∞}

private theorem repeat_same (fixed : ∀ m, ¬ valid m → Pr{let r ← draw}[accept m r] ≤ ε)
    (s : PP × C × S) (l : Response R M D) (bad : ¬ valid l.message) :
    Pr{let r ← resume cs a draw s}[r.message = l.message ∧ Wins valid accept r] ≤ ε := by
  apply le_trans _ (fixed _ bad)
  apply prEvent_bind_le_prEvent_of_support draw
  intro challenge _ fails
  simp only [bind_pure_comp, prEvent_map]
  apply prEvent_eq_zero_of_forall_not
  rintro md ⟨same, _, _, ok⟩
  exact fails (same ▸ ok)

/-- If an invalid fixed message passes a fresh challenge with probability at most
`ε`, the real adaptive opening probability `p` satisfies `p² ≤ binding + p ε`. -/
theorem falseAcceptance_sq_le [DecidableEq M]
    (fixed : ∀ m, ¬ valid m → Pr{let r ← draw}[accept m r] ≤ ε) :
    falseAcceptance cs a draw valid accept ^ 2 ≤ bindingAdvantage cs (bindingProver cs a draw) +
      falseAcceptance cs a draw valid accept * ε := by
  let win := Wins (D := D) valid accept
  let both := fun p : Response R M D × Response R M D => win p.1 ∧ win p.2
  let same := fun p : Response R M D × Response R M D => win p.1 ∧ p.2.message = p.1.message ∧ win p.2
  let pairs := start cs a >>= pairRun cs a draw
  have fork := prEvent_bind_sq_le_bind_pair (start cs a) (resume cs a draw) win
  have first : falseAcceptance cs a draw valid accept ^ 2 ≤ Pr{let p ← pairs}[both p] := by
    simpa only [falseAcceptance, pairs, pairRun, both, win, map_bind, bind_pure_comp,
      Functor.map_map, Function.comp_def] using fork
  have split : Pr{let p ← pairs}[both p] ≤ Pr{let p ← pairs}[collision p = true] + Pr{let p ← pairs}[same p] := by
    refine (prEvent_mono _ _ _ ?_).trans (prEvent_or_le _ _ _)
    rintro ⟨l,r⟩ ⟨hl,hr⟩
    by_cases h : l.message = r.message
    · exact Or.inr ⟨hl, h.symm, hr⟩
    · exact Or.inl (by simpa only [collision, h, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        Bool.and_eq_true] using And.intro hl.1 hr.1)
  have chance := prEvent_bind_le_prEvent_mul_of_forall_le
    (start cs a >>= fun s => Prod.mk s <$> resume cs a draw s)
    (fun z => Prod.mk z.2 <$> resume cs a draw z.1) (fun z => win z.2) same (ε := ε)
  have bound := chance (by
    rintro ⟨s,l⟩ hl
    rw [prEvent_map]
    simpa only [same, hl, true_and] using repeat_same cs a draw valid accept fixed s l hl.2.1)
    (by
      rintro ⟨s,l⟩ hl
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ (fun _ h => hl h.1))
  refine first.trans (split.trans (add_le_add (collision_eq cs a draw).le ?_))
  simpa only [pairs, pairRun, falseAcceptance, win, bind_assoc, bind_pure_comp, bind_map_left,
    map_bind, Functor.map_map, Function.comp_def] using bound

/-- In ordinary real probabilities the adaptive opening costs at most the
square root of the named adversary's binding advantage beyond the fixed error. -/
theorem falseAcceptance_le [DecidableEq M] (finite : ε ≠ ∞)
    (fixed : ∀ m, ¬ valid m → Pr{let r ← draw}[accept m r] ≤ ε) :
    (falseAcceptance cs a draw valid accept).toReal ≤ ε.toReal +
      Real.sqrt (bindingAdvantage cs (bindingProver cs a draw)).toReal := by
  let p := falseAcceptance cs a draw valid accept
  let b := bindingAdvantage cs (bindingProver cs a draw)
  have hp : p ≠ ∞ := prEvent_ne_top _
  have hb : b ≠ ∞ := by
    change 𝒟[cs.bindingExperiment (bindingProver cs a draw)] {true} ≠ ∞
    rw [← prEvent_eq_evalDist_singleton]
    exact prEvent_ne_top _
  have hm := ENNReal.mul_ne_top hp finite
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, hm⟩)
    (falseAcceptance_sq_le cs a draw valid accept fixed)
  change (p ^ 2).toReal ≤ (b + p * ε).toReal at h
  rw [ENNReal.toReal_pow, ENNReal.toReal_add hb hm, ENNReal.toReal_mul] at h
  change p.toReal ≤ ε.toReal + Real.sqrt b.toReal
  by_contra! tooLarge
  have lt₁ : Real.sqrt b.toReal < p.toReal := by linarith [ENNReal.toReal_nonneg (a := ε)]
  have lt₂ : Real.sqrt b.toReal < p.toReal - ε.toReal := by linarith
  nlinarith [mul_lt_mul'' lt₁ lt₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (ENNReal.toReal_nonneg (a := b))]

/-- In the hash instantiation, two valid openings give a keyed collision under
the same public key. Both the binding adversary and the reduction are explicit. -/
theorem hash_falseAcceptance_sq_le [DecidableEq M] [DecidableEq C] [DecidableEq D] [SampleableType D]
    (H : CollisionResistance.KeyedHashFamily PP (M × D) C)
    (fixed : ∀ m, ¬ valid m → Pr{let r ← draw}[accept m r] ≤ ε) :
    let cs := H.toCommitment
    let p := falseAcceptance cs a draw valid accept
    p ^ 2 ≤ CollisionResistance.keyedCRAdvantage H
      (CollisionResistance.bindingAdversary_toKeyedCRAdversary (bindingProver cs a draw)) + p * ε :=
  (falseAcceptance_sq_le H.toCommitment a draw valid accept fixed).trans
    (add_le_add (CollisionResistance.bindingAdvantage_toCommitment_le_keyedCRAdvantage H _) le_rfl)

end CleanArkLib.CommittedCheck
