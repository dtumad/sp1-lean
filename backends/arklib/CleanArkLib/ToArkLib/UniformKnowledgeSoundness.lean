/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import CleanArkLib.ToArkLib.ExtractorAccess
public import ArkLib.Interactive.Security.MeasuredKnowledgeSoundness

/-!
# Knowledge soundness with one extractor program

`nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle` fixes the program, its operations and a
budget before the statement, transcript, output witness and query logs are given to the
extractor. Only the operation handler sees these inputs. The handler can read both the prover and
verifier logs.

The program can depend on public parameters such as a field or an evaluation domain. Its
budget bounds the declared operations on every path at those parameters. As in
`nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle`, the budget excludes the output decoder, the
work of answering operations and computation between calls. A client must name the access
interface to say how much information a single operation returns.

For an extractor that ignores the logs, this specializes to ArkLib's measured contract
at the same error and budget. This is the arbitrary-oracle plain game from
ArkLib #1908. Replace it together with the local ExtractorAccess when upstream lands.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM OracleComp OracleSpec
open scoped ENNReal

namespace Extractor

/-- The inputs supplied to a straight-line extractor after a run of the plain protocol. -/
structure PlainInput {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn DecodedWit : Type) where
  /-- The input statement. -/
  stmt : StmtIn
  /-- The completed transcript. -/
  tr : Transcript protocol
  /-- The decoded output witness. -/
  out : DecodedWit
  /-- Queries and answers of the prover. -/
  proveLog : QueryLog ambient
  /-- Queries and answers of the verifier. -/
  verifyLog : QueryLog ambient
section Plain

variable {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {StmtIn WitIn DecodedWit Kind : Type}

/-- The program gives the extractor's result at every input, including arbitrary logs. -/
def StraightLine.UniformlyRealizedBy (E : StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (A : Access (PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) : Prop :=
  ∀ stmt tr out lp lv, (E stmt tr out lp lv).run = pure (A.run code ⟨stmt, tr, out, lp, lv⟩)

/-- A program indexed by the statement and transcript, with only the output witness
as its view, forces the extractor to give the same answer on all log pairs. This holds
for every cost type and requires no budget. -/
theorem StraightLine.RealizedBy.run_eq_empty_logs {ω : Type}
    {E : StraightLine ambient protocol StmtIn WitIn DecodedWit}
    {P : StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit ω} (h : E.RealizedBy P)
    (stmt : StmtIn) (tr : Transcript protocol) (out : DecodedWit) (lp lv : QueryLog ambient) :
    (E stmt tr out lp lv).run = (E stmt tr out [] []).run :=
  (h stmt tr out lp lv).trans (h stmt tr out [] []).symm

/-- Fix the statement and transcript and supply empty logs to the handler. -/
def Access.plainProgram (A : Access (PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) :
    StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit (Kind → ℕ) :=
  fun stmt tr => (A.measured code).contramap fun out => ⟨stmt, tr, out, [], []⟩

end Plain
end Extractor

section Plain

variable {ι : Type} {ambient : OracleSpec ι}
  {protocol : ProtocolSpec} {StmtIn WitIn StmtOut DecodedWit Kind : Type}
  {ProverOut : Transcript protocol → Type}

/-- Non-adaptive knowledge soundness with one program and one budget for all inputs. The
extractor may read both query logs through operations of `A`. -/
def Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞)
    (A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle inputRelation outputRelation D E ε ∧
    E.UniformlyRealizedBy A code ∧ A.CostAtMost code budget


/-- Specializing the program at the statement and transcript preserves the game and budget
exactly when the extractor ignores the query logs. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResources.measured_iff
    {V : Verifier ambient protocol StmtIn StmtOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit}
    {E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit} {ε : ℝ≥0∞}
    {A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn DecodedWit) Kind}
    {code : FreeM A.ops (Option WitIn)} {budget : Kind → ℕ}
    (h : V.nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle oracle
      inputRelation outputRelation D E ε A code budget) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε (A.plainProgram code) (fun _ _ => budget) ↔
    ∀ stmt tr out lp lv, (E stmt tr out lp lv).run = (E stmt tr out [] []).run := by
  refine ⟨fun hm => hm.2.1.run_eq_empty_logs, fun hlog => ?_⟩
  exact ⟨h.1, fun stmt tr out lp lv => (hlog stmt tr out lp lv).trans (h.2.1 stmt tr out [] []),
    fun _ _ => h.2.2.measured.contramap _⟩

end Plain
end Interactive
