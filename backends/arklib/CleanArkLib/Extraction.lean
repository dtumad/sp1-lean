/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.ToArkLib.UniformKnowledgeSoundness
public import ToClean.Gadgets.CheckedByteChunkReads

/-! # Recovering a byte queue from a valid output assignment

Fix a public claim before the game. The statement in the game is then `Unit`.
The adversary's output witness is the entire assignment. `knowledge` requires a proof
that projecting the source queue of any valid assignment gives a semantic witness.
It concludes that on acceptance with a valid decoded output witness, extraction never
fails. This conclusion alone supplies no way to obtain an assignment from a commitment.

`program` reads one field at a time, using the same code for every assignment and
transcript. The first byte field has no effect, including on malformed queues.
The reader skips it, making `3 * q - 1` requests. The argument `source`
in `access` specifies exactly which columns the handler uses. Applying the theorem
to an installation requires identifying that projection. This count excludes the
cost of computing the projection, authenticating cells, running the verifier and
decoding the local copies.

`checked_knowledge` uses a different fixed program. Its cost on all paths is
at most `2 * q - 1` and it agrees with the raw decoder on valid assignments.
-/

@[expose] public section

namespace CleanArkLib.Extraction

open Clean PFunctor FreeM Interactive Interaction OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)

section Project

variable {X Y : Type} (f : X → Y)

/-- The output witness is the entire assignment. The decoder passes it on unchanged. -/
def decoder (X : Type) : Extractor.OutputDecoder (roles := plainRoles) (protocol := protocol)
    (ProverOut := fun _ => X) (WitOut := fun _ => X) Unit X where
  claim _ _ := some ()
  witness obs _ _ := some obs.2.1
  convert _ _ := id

/-- The reference extractor returns the specified witness from the assignment. -/
def project : Extractor.StraightLine ambient protocol Unit Y (fun _ => X) :=
  fun _ _ x _ _ => pure (f x)

private def projectOutput (obs : Outcome plainRoles protocol (fun _ => X) Unit) :=
  obs.2.2.map fun _ => f obs.2.1

private theorem run_project (V : Verifier ambient protocol Unit Unit) (stmt : Unit)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => X)) :
    extractionGame V (decoder protocol X).reader (project ambient protocol f) stmt prover =
      (fun obs => (obs, projectOutput protocol f obs)) <$> V.runWithCoins stmt prover := by
  rw [← V.runWithLog_fst, Functor.map_map, map_eq_bind_pure_comp]
  unfold extractionGame
  rw [Verifier.liftWorld_self]
  refine bind_congr fun y => ?_
  rcases y with ⟨⟨tr, out, _ | t⟩, lp, lv⟩ <;>
    simp [decoder, Extractor.OutputDecoder.reader, project, projectOutput]

private theorem project_valid (valid : X → Prop) (result : Y → Prop)
    (sound : ∀ v, valid v → result (f v)) (obs : Outcome plainRoles protocol (fun _ => X) Unit)
    (ok : (decoder protocol X).judgement.valid {z | valid z.2} obs) :
    ∃ y ∈ projectOutput protocol f obs, result y := by
  obtain ⟨t, hv, w, hw, good⟩ := ok
  change obs.2.2 = some t at hv
  change some obs.2.1 = some w at hw
  obtain rfl := Option.some.inj hw
  exact ⟨f obs.2.1, by simp [projectOutput, hv], sound _ good⟩

-- A deterministic projection of every valid output witness preserves the observed
-- outcome and leaves the extraction failure event empty.
private theorem project_knowledge (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (valid : X → Prop) (result : Y → Prop) (sound : ∀ v, valid v → result (f v)) :
    V.nonAdaptiveKnowledgeSoundnessWith oracle {z | result z.2} {z | valid z.2}
      (decoder protocol X) (project ambient protocol f) 0 := by
  simp only [Verifier.nonAdaptiveKnowledgeSoundnessWith, nonAdaptiveStraightLine,
    Verifier.nonAdaptiveModel, AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  intro stmt prover
  have marginal := nonAdaptiveStraightLine_marginal Y V oracle
    (decoder protocol X).reader (project ambient protocol f) stmt prover
  refine ⟨marginal, le_rfl, ?_⟩
  let : MeasurableSpace (Outcome plainRoles protocol (fun _ => X) Unit × Option Y) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete, run_project, StatefulOracle.experiment_map, prEvent_map]
  refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le
  rintro obs _ ⟨ok, fail⟩
  obtain ⟨y, hy, good⟩ := project_valid protocol f valid result sound obs ok
  exact fail y hy good

end Project

open Gadgets.ByteChunks Gadgets.ByteChunks.Reader

variable {X : Type} {p q : Nat} [Fact p.Prime]

/-- Ordered chunks of bytes after decoding the source queue. -/
abbrev Tape := List (List (BitVec 8))

/-- Retrieve a field of the packed source queue in the output assignment. In a concrete
installation, `source` names the projection of these three columns from the assignment. -/
def access (source : X → Input q (F p)) :
    Extractor.Access (Extractor.PlainInput ambient protocol Unit (fun _ => X)) Unit where
  ops := monomial (Col × Fin q) (F p)
  answer x := cell (source x.out)
  cost _ _ := 1
  zero_eq _ h := by
    have := congrFun h ()
    contradiction

/-- The program depends only on the prime and public queue capacity. -/
def program (p q : Nat) [Fact p.Prime] :
    FreeM (monomial (Col × Fin q) (F p)) (Option Tape) :=
  some <$> decode q

/-- The program realizes the projection on every output, even an invalid one. -/
theorem realizes (source : X → Input q (F p)) :
    (project ambient protocol (opened ∘ source)).UniformlyRealizedBy
      (access ambient protocol source) (program p q) := by
  intro stmt tr out lp lv
  erw [program, Extractor.Access.run_map]
  exact congrArg (fun x => (pure (some x) : OracleComp (unifSpec + ambient) (Option Tape)))
    (decode_eq (source out)).symm

/-- The reader skips only the first value cell. Natural subtraction handles zero capacity. -/
theorem program_charge (path : Path (program p q)) :
    Path.charge (fun _ => 1) (program p q) path = 3 * q - 1 :=
  (Path.charge_pullMap (c := fun _ => (1 : Nat)) some (decode (p := p) q) path).trans
    (decode_charge _ _)

omit [Fact p.Prime] in
/-- Transfer a PolyFun read bound to ArkLib's fixed program. Neither the
output witness nor its transcript can choose the code. -/
theorem reader_budget (source : X → Input q (F p)) {r : Program p q} {b : ℕ}
    (bounded : r.IsChargeBound (fun _ => 1) b) :
    (access ambient protocol source).CostAtMost (some <$> r) (fun _ => b) := by
  apply Extractor.Access.CostAtMost.map
  intro path i
  erw [Path.charge_apply]
  have h := Path.charge_le_of_isChargeBound bounded path
  rw [zero_add] at h
  exact h

/-- A cheaper total projection. Its value on invalid queues can differ
from the raw decoder. Only its behavior on valid outputs matters for knowledge. -/
def checked (x : Input q (F p)) : Tape := Reader.run (cell x) (decodeChecked q)

/-- No validity bit is provided to this program. It queries the same individual fields. -/
def checkedProgram (p q : ℕ) [Fact p.Prime] :
    FreeM (monomial (Col × Fin q) (F p)) (Option Tape) :=
  some <$> decodeChecked q

/-- The adaptive decoder's worst-case budget covers every answer sequence. -/
theorem checked_budget (source : X → Input q (F p)) :
    (access ambient protocol source).CostAtMost (checkedProgram p q) (fun _ => 2 * q - 1) :=
  reader_budget ambient protocol source (decodeChecked_cost q)

/-- The same budget applies to every source projection and transcript. -/
theorem program_budget (source : X → Input q (F p)) :
    (access ambient protocol source).CostAtMost (program p q) (fun _ => 3 * q - 1) :=
  reader_budget ambient protocol source ((decode_cost q _).mpr le_rfl)

/-- If every raw queue can occur as a projection of the output type, the fixed
access interface has this exact minimum budget for realizing the projection.
A transcript witnesses that the uniformity condition has an input. The claim
concerns all outputs, including ones rejected by the verifier. -/
theorem budget_iff (hp : 2 ^ 8 < p) (tr : Transcript protocol)
    (source : X → Input q (F p)) (onto : Function.Surjective source) (b : Nat) :
    let A := access ambient protocol source
    (∃ code : FreeM A.ops (Option Tape),
      (project ambient protocol (opened ∘ source)).UniformlyRealizedBy A code ∧
        A.CostAtMost code (fun _ => b)) ↔ 3 * q - 1 ≤ b := by
  intro A
  constructor
  · rintro ⟨code, correct, budget⟩
    let get : Option Tape → Tape := fun x => x.getD []
    let t : Program p q := get <$> code
    refine (Reader.projection_budget_iff hp q b).mp ⟨t, ?_, ?_⟩
    · intro x
      obtain ⟨v, rfl⟩ := onto x
      let y : Extractor.PlainInput ambient protocol Unit (fun _ => X) := ⟨(), tr, v, [], []⟩
      have h := correct () tr v [] []
      change (pure (some (opened (source v))) : OracleComp (unifSpec + ambient) (Option Tape)) =
        pure (A.run code y) at h
      change A.run (get <$> code) y = _
      rw [OracleComp.pure_inj] at h
      rw [A.run_map, ← h]
      rfl
    · apply Path.isChargeBound_of_forall_charge_le t.programProgress_of_nonempty
      intro path
      have h := (budget.map get) path ()
      erw [Path.charge_apply] at h
      rw [zero_add]
      exact h
  · intro hb
    exact ⟨program p q, realizes ambient protocol source,
      (program_budget ambient protocol source).mono (fun _ => hb)⟩

/-- At one fixed public claim, projecting a valid assignment to its source queue and
decoding the queue yields a valid witness. The plain game keeps its actual verifier,
adversarial strategy, challenge distribution and query logs. Error zero concerns only
extraction conditional on a valid output witness. -/
theorem knowledge (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (source : X → Input q (F p)) (valid : X → Prop) (result : Tape → Prop)
    (sound : ∀ v, valid v → result (opened (source v))) :
    V.nonAdaptiveKnowledgeSoundnessWithUniformResources oracle
      {z | result z.2} {z | valid z.2} (decoder protocol X)
      (project ambient protocol (opened ∘ source)) 0 (access ambient protocol source)
      (program p q) (fun _ => 3 * q - 1) :=
  ⟨project_knowledge ambient protocol (opened ∘ source) V oracle valid result sound,
    realizes ambient protocol source, program_budget ambient protocol source⟩

/-- If the existing output relation enforces the Clean assertion, a fixed
adaptive reader realizes a cheaper total projection. The input relation
and observed output of the verifier are unchanged. -/
theorem checked_knowledge (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (source : X → Input q (F p)) (valid : X → Prop) (result : Tape → Prop)
    (hp : 2^8 < p) (canonical : ∀ v, valid v → (Gadgets.ByteChunks.circuit q hp).Spec (source v))
    (sound : ∀ v, valid v → result (opened (source v))) :
    V.nonAdaptiveKnowledgeSoundnessWithUniformResources oracle
      {z | result z.2} {z | valid z.2} (decoder protocol X)
      (project ambient protocol (checked ∘ source)) 0 (access ambient protocol source)
      (checkedProgram p q) (fun _ => 2 * q - 1) := by
  refine ⟨project_knowledge ambient protocol (checked ∘ source) V oracle valid result ?_, ?_,
    checked_budget ambient protocol source⟩
  · intro v ok
    rw [Function.comp_apply, checked, decodeChecked_eq hp (canonical v ok)]
    exact sound v ok
  · intro stmt tr out lp lv
    erw [checkedProgram, Extractor.Access.run_map]
    rfl

/-- Even one byte requires information from the output assignment. No lawful access
interface realizes the projection on both zero and one with a zero budget. -/
theorem one_byte_requires_read {Kind : Type} (hp : 2 ^ 8 < p) (room : 2 ≤ q)
    (tr : Transcript protocol)
    (A : Extractor.Access (Extractor.PlainInput ambient protocol Unit
      (fun _ => Input q (F p))) Kind)
    (code : FreeM A.ops (Option Tape))
    (h : (project ambient protocol opened).UniformlyRealizedBy A code) :
    ¬ A.CostAtMost code 0 := by
  intro free
  have read (v : BitVec 8) :
      some [[v]] = A.run code ⟨(), tr, pack q [[v]], [], []⟩ := by
    have eq := h () tr (pack q [[v]]) [] []
    change (pure (some (opened (pack (p := p) q [[v]]))) :
      OracleComp (unifSpec + ambient) (Option Tape)) = pure _ at eq
    rw [OracleComp.pure_inj, opened_pack hp room] at eq
    exact eq
  have eq := (read 0).trans ((A.run_eq_of_zero free _ _).trans (read 1).symm)
  exact (by decide : (some [[0]] : Option Tape) ≠ some [[1]]) eq

end CleanArkLib.Extraction
