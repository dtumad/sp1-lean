module

public import CleanArkLib.Extraction
import Mathlib.Tactic.NormNum.Prime
meta import ToClean.Gadgets.CheckedByteChunkReads

/-! # Two private branches of a fixed measured byte reader

Two slots require five requests for the raw projection and three for the
checked projection. Both agree on valid assignments. The costed game also
retains the ordinary measured guarantee at the same budget.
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

-- The same field interface implements the checked projection in three reads.
example (b : Nat) :
    let protocol : ProtocolSpec := .pure ⟨⟩
    let source := id (α := Input 2 (F 257))
    let A := access unifSpec protocol source
    (∃ code : FreeM A.ops (Option Tape),
       (project unifSpec protocol checked).UniformlyRealizedBy A code ∧
       A.CostAtMost code (fun _ => b)) ↔ 3 ≤ b :=
  checked_budget_iff unifSpec (.pure ⟨⟩) (by decide : 2 ^ 8 < 257) ⟨⟩
    (id (α := Input 2 (F 257))) Function.surjective_id b

private def observed (q : Nat) (xs : Tape) : Option Tape × (Unit → ℕ) :=
  let A := access unifSpec (.pure ⟨⟩) (id (α := Input q (F 257)))
  A.runWithCost (checkedProgram 257 q) ⟨(), ⟨⟩, pack q xs, [], []⟩

private theorem observed_eq (q : Nat) (xs : Tape) (h : Gadgets.ByteChunks.cost xs ≤ q) :
    observed q xs = (some xs, fun _ => Reader.checkedReads q (Gadgets.ByteChunks.cost xs)) := by
  unfold observed
  erw [checkedProgram, runWithCost_reader]
  dsimp only [id_eq]
  rw [Reader.decodeChecked_pack (by decide : 2 ^ 8 < 257) xs h,
    Reader.decodeChecked_pack_reads (by decide : 2 ^ 8 < 257) xs h]

-- An empty tape, an empty chunk, a zero byte and a second marker are distinct.
example : observed 0 [] = (some [], fun _ => 0) :=
  observed_eq _ _ (by decide)

example : observed 2 [] = (some [], fun _ => 3) :=
  observed_eq _ _ (by decide)

example : observed 2 [[]] = (some [[]], fun _ => 3) :=
  observed_eq _ _ (by decide)

example : observed 2 [[], []] = (some [[], []], fun _ => 2) :=
  observed_eq _ _ (by decide)

example (x : BitVec 8) : observed 2 [[x]] = (some [[x]], fun _ => 2) :=
  observed_eq _ _ (by simp [Gadgets.ByteChunks.cost])

-- Only the first padding slot is needed once the tape contains a byte.
example : observed 10 [[0]] = (some [[0]], fun _ => 4) :=
  observed_eq _ _ (by decide)

example (b : Nat) :
    (∃ t : Reader.Program 257 5,
      (∀ x, (circuit 5 (by decide : 2 ^ 8 < 257)).Spec x →
        Reader.run (Reader.cell x) t = opened x) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 8 ≤ b :=
  Reader.canonical_budget_iff (by decide : 2 ^ 8 < 257) 5 b

-- Fixing the address list costs five more reads at this capacity.
example (b : Nat) :
    (∃ (t : Reader.Program 257 5) (xs : List (Reader.Col × Fin 5)),
      (∀ x, (circuit 5 (by decide : 2 ^ 8 < 257)).Spec x →
        Reader.run (Reader.cell x) t = opened x) ∧
      (∀ x, (circuit 5 (by decide : 2 ^ 8 < 257)).Spec x →
        Path.positions t (Path.ofHandler (Reader.cell x) t) = xs) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 13 ≤ b :=
  Reader.canonical_fixed_budget_iff (by decide : 2 ^ 8 < 257) 5 b

example (b : Nat) :
    (∃ t : Reader.Program 257 5, (∀ x, Reader.run (Reader.cell x) t = opened x) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 14 ≤ b :=
  Reader.projection_budget_iff (by decide : 2 ^ 8 < 257) 5 b

-- Two queues of the same length can have different adaptive address lists.
private def addresses (t : Reader.Program 257 5) (xs : Tape) : List (Reader.Col × Fin 5) :=
  Path.positions t (Path.ofHandler (Reader.cell (pack (p := 257) 5 xs)) t)

#guard
  let xs := addresses (Reader.decodeChecked 5) [[1, 2], []]
  let ys := addresses (Reader.decodeChecked 5) [[1], [2]]
  xs.length == 8 && ys.length == 8 && xs != ys
#guard
  let xs := addresses (Reader.decodeFixed 5) [[1, 2], []]
  let ys := addresses (Reader.decodeFixed 5) [[1], [2]]
  xs.length == 13 && xs == ys
#guard Reader.run (Reader.cell (pack (p := 257) 5 [[1, 2], []])) (Reader.decodeFixed 5) ==
  [[1, 2], []]
#guard Reader.run (Reader.cell (pack (p := 257) 5 [[1], [2]])) (Reader.decodeFixed 5) ==
  [[1], [2]]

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
