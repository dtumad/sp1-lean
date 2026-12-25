module

public import SP1Clean.Native.Operations.BoundaryPayloadParts

/-! # Chronological changes to the complete boundary payload

A single row consumes the complete grouped change for one retirement and applies
the public limit at that cut. Its output rank is one above the retirement clock,
so two successive live rows must have strictly increasing clocks. Padding rows
allow zero operands and never touch the private chronology.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

/-- A chronological cursor with the full live payload at that cut. -/
abbrev Cut := ProvablePair (fields 3) (fields 3)

/-- Unit cursor for the chronology across distinct retirement clocks. -/
@[expose] def cutChannel {p : ℕ} : Channel (ZMod p) Cut where
  name := "sp1.native.boundary_payload_cut"
  Guarantees _ _ := True

/-- Physical row closing one nonempty retirement group. -/
structure Retirement (F : Type) where
  /-- Incoming clock of the retiring instruction. -/
  clock : fields 3 F
  /-- Number of source contributions accounted for at this clock. -/
  count : fields 3 F
  /-- Clock rank consumed from the preceding retirement or incoming endpoint. -/
  previousRank : fields 3 F
  /-- One plus the retirement clock for an active row. -/
  nextRank : fields 3 F
  /-- Atomic payload update for all contributions at this clock. -/
  change : Step F
  /-- One for an occupied physical row and zero for padding. -/
  active : F
deriving ProvableStruct
provable_struct_eval_lemmas Retirement

/-- The group that issues this demand provides both checked sides of the signed sum. -/
@[expose] def Retirement.summary {F} (r : Retirement F) : Prefix F :=
  ⟨r.clock,r.count,r.change.amounts.consumed,r.change.amounts.produced⟩

/-- Every retirement group starts at zero independently of all other clocks. -/
@[expose] def Retirement.start {F} [Zero F] (r : Retirement F) : Prefix F := ⟨r.clock,0,0,0⟩

/-- Previous rank can start at zero even when the first genuine retirement has clock zero. -/
@[expose] def Retirement.advance {F} [Zero F] (r : Retirement F) : AddressSum.Inputs F :=
  ⟨r.clock,#v[r.active,0,0],r.nextRank⟩

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The limit is tested after the entire group. Its initial prefix is consumed by the first part. -/
@[expose] def retirementMain (limit : ℕ) (r : Var Retirement (ZMod p)) : Circuit (ZMod p) Unit := do
  assertBool r.active
  assertion AddressSum.circuit r.advance
  assertion WordRangeCheck.circuit (Address.asWord r.previousRank)
  assertion AddressOrder.circuit ⟨r.previousRank,r.clock⟩
  assertion (circuit limit) r.change
  summaryChannel.pullIf r.active r.summary
  prefixChannel.pushIf r.active r.start
  cutChannel.pullIf r.active (r.previousRank,r.change.amounts.before)
  cutChannel.pushIf r.active (r.nextRank,r.change.amounts.after)

instance retirementElaborated (limit : ℕ) :
    ElaboratedCircuit (ZMod p) Retirement unit (retirementMain limit) := by elaborate_circuit

/-- A strictly increasing rank at each live step, with exactly the signed byte change. -/
@[expose] def Retirement.Valid (limit : ℕ) (r : Retirement (ZMod p)) : Prop :=
  IsBool r.active ∧ AddressSum.Spec r.advance ∧ Address.Bounded r.previousRank ∧
    Address.toNat r.previousRank ≤ Address.toNat r.clock ∧ Spec limit r.change

omit [Fact (2^17 < p)] in
private theorem eval_word (env : Environment (ZMod p)) (a : fields 3 (Expression (ZMod p))) :
    eval env (Address.asWord a) = Address.asWord (eval env a) := by
  simp only [Address.asWord,circuit_norm]

/-- Clean checks the clock order, the signed balance and the actual public ceiling. -/
@[expose] def retirementCircuit (limit : ℕ) : GeneralFormalCircuit (ZMod p) Retirement unit where
  name := (summaryChannel (p := p)).name
  main := retirementMain limit
  elaborated := retirementElaborated limit
  computableWitnesses := by computable_witnesses [Retirement.advance,Retirement.summary,Retirement.start,Address.asWord]
  Spec r _ _ := r.Valid limit
  ProverAssumptions r _ _ := r.Valid limit
  channelsWithRequirements := [summaryChannel.toRaw,prefixChannel.toRaw,cutChannel.toRaw]
  soundness := by
    circuit_proof_start [retirementMain,Retirement.Valid,Retirement.advance,circuit,
      AddressSum.circuit,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      AddressOrder.circuit,eval_word,summaryChannel,prefixChannel,cutChannel]
    obtain ⟨active,advance,word,ordered,change⟩ := h_holds
    have bounded := Address.bounded_of_isU64_asWord word
    exact ⟨⟨active,advance,bounded,ordered ⟨bounded,advance.1⟩,change⟩,by tauto⟩
  completeness := by
    circuit_proof_start [retirementMain,Retirement.Valid,Retirement.advance,circuit,
      AddressSum.circuit,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      AddressOrder.circuit,eval_word,summaryChannel,prefixChannel,cutChannel]
    obtain ⟨active,advance,bounded,ordered,change⟩ := h_assumptions
    exact ⟨active,advance,Address.isU64_asWord bounded,⟨⟨bounded,advance.1⟩,ordered⟩,change⟩

/-- Summary demand, generated only by a terminal part at the same retirement clock. -/
@[expose] def retirementComponent (limit : ℕ) : Component (ZMod p) where
  circuit := retirementCircuit limit
  generation := Witgen.HintIndex.unitDemandKeys (summaryChannel (p := p)).name summaryChannel .push
    (fun m => [m.clock[0].val,m.clock[1].val,m.clock[2].val]) Retirement.summary Retirement.active

end SP1Clean.BoundaryPayload
