module

public import CleanArkLib.Extraction
import Mathlib.Tactic.NormNum.Prime

/-! # Two private branches of a fixed measured byte reader

Both queues admit a code with five requests. Four cannot suffice uniformly
on all raw outputs. The costed game also retains the ordinary measured
guarantee at the same budget.
-/

namespace CleanArkLibTest.Extraction

open CleanArkLib.Extraction Clean PFunctor FreeM Interactive Interaction OracleComp OracleSpec Gadgets.ByteChunks

private instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- The same five requests suffice for every byte value. -/
public theorem singleton (x : BitVec 8) :
    letI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let protocol : ProtocolSpec := .pure ⟨⟩
    let queue := pack (p := 257) 2 [[x]]
    let A := access unifSpec protocol (id (α := Input 2 (F 257)))
    let code := program 257 2
    let y : Extractor.PlainInput unifSpec protocol Unit (fun _ => Input 2 (F 257)) :=
      ⟨(), ⟨⟩, queue, [], []⟩
    A.run code y = some [[x]] ∧ Path.charge A.cost code (Path.ofHandler (A.answer y) code) () = 5 := by
  intro protocol queue A code y
  constructor
  · have h := realizes unifSpec protocol (id (α := Input 2 (F 257))) () ⟨⟩ queue [] []
    change (pure (some (opened queue)) : OracleComp (unifSpec + unifSpec) (Option Tape)) =
      pure (A.run code y) at h
    rw [OracleComp.pure_inj] at h
    rw [← h]
    exact congrArg some (opened_pack (by decide) (by simp [Gadgets.ByteChunks.cost]))
  · erw [Path.charge_apply]
    exact program_charge _

example {ι X : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (source : X → Input 2 (F 257)) (valid : X → Prop) (result : Tape → Prop)
    (sound : ∀ v, valid v → result (opened (source v))) :
    V.nonAdaptiveKnowledgeSoundnessWithResources oracle
      {z | result z.2} {z | valid z.2} (decoder protocol X)
      (project ambient protocol (opened ∘ source)) 0
      ((access ambient protocol source).plainProgram (program 257 2))
      (fun _ _ _ => 5) :=
  (knowledge ambient protocol V oracle source valid result sound).toMeasured
    (by intros; rfl)

-- The adaptive reader cannot serve as a lossless projection on malformed
-- data. A contradiction here would collapse the raw five-read lower bound.
example : ∃ x : Input 2 (F 257), ¬ (circuit 2 (by decide : 2 ^ 8 < 257)).Spec x ∧
    checked x ≠ opened x := by
  by_contra! h
  have eq : ∀ x : Input 2 (F 257), checked x = opened x := by
    intro x
    by_cases ok : (circuit 2 (by decide : 2 ^ 8 < 257)).Spec x
    · exact Reader.decodeChecked_eq _ ok
    · exact h x ok
  have bad := (Reader.projection_budget_iff (by decide : 2 ^ 8 < 257) 2 3).mp
    ⟨_, eq, Reader.decodeChecked_cost 2⟩
  exact (by decide : ¬ 3 * 2 - 1 ≤ 3) bad

-- Five is the exact budget on these two-slot outputs.
example (b : Nat) :
    let protocol : ProtocolSpec := .pure ⟨⟩
    let source := id (α := Input 2 (F 257))
    let A := access unifSpec protocol source
    (∃ code : FreeM A.ops (Option Tape),
       (project unifSpec protocol (opened ∘ source)).UniformlyRealizedBy A code ∧
       A.CostAtMost code (fun _ => b)) ↔ 5 ≤ b :=
  budget_iff unifSpec (.pure ⟨⟩) (by decide : 2 ^ 8 < 257) ⟨⟩
    (id (α := Input 2 (F 257))) Function.surjective_id b

private def allowed (x : Input 2 (F 257)) : Prop := x = pack 2 [[0]] ∨ x = pack 2 [[1]]
private def branch (xs : Tape) : Prop := xs = [[0]] ∨ xs = [[1]]

private theorem uniform {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)) :
    V.nonAdaptiveKnowledgeSoundnessWithUniformResources oracle
      {z | branch z.2} {z | allowed z.2} (decoder protocol (Input 2 (F 257)))
      (project ambient protocol opened) 0
      (access ambient protocol (id (α := Input 2 (F 257))))
      (program 257 2) (fun _ => 5) := by
  refine knowledge ambient protocol V oracle id allowed branch ?_
  rintro v (rfl | rfl)
  · exact Or.inl (opened_pack (by decide) (by decide))
  · exact Or.inr (opened_pack (by decide) (by decide))

-- As in ArkLib's FRI regression, retain the actual decoder, relation, named
-- extractor, field operations and prices. Allowing the *program* to depend
-- on the output makes the ordinary resource bound vacuous.
private def selected (protocol : ProtocolSpec) :
    Extractor.StraightLineProgram plainRoles protocol Unit Tape
      (fun _ => Input 2 (F 257)) (Unit → ℕ) :=
  fun _ _ =>
    { View := Input 2 (F 257)
      view := id
      Op := Reader.Col × Fin 2
      spec := fun _ _ => F 257
      program := fun queue => pure (some (opened queue))
      answer := Reader.cell
      cost := fun _ _ => 1 }

example {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (tr : Transcript protocol) :
    V.nonAdaptiveKnowledgeSoundnessWithResources oracle
      {z | branch z.2} {z | allowed z.2} (decoder protocol (Input 2 (F 257)))
      (project ambient protocol opened) 0 (selected protocol) (fun _ _ => 0) ∧
    ∀ (A : Extractor.Access (Extractor.PlainInput ambient protocol Unit
          (fun _ => Input 2 (F 257))) Unit) (code : FreeM A.ops (Option Tape)),
      (project ambient protocol opened).UniformlyRealizedBy A code →
        ¬ A.CostAtMost code 0 := by
  exact ⟨⟨(uniform ambient protocol V oracle).1, fun _ _ _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩,
    one_byte_requires_read ambient protocol (by decide) (by decide) tr⟩

end CleanArkLibTest.Extraction
