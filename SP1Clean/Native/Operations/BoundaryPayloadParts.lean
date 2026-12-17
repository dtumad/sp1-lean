module

public import SP1Clean.Native.Operations.BoundaryPayloadStep
public import ToClean.Air.HintIndex
public import Clean.Air.FlatComponent

/-! # Grouping authenticated payload changes at retirement

One unit receipt names an actual RAM transfer or a host call. A private cursor
accumulates consumed and produced bytes at the same retirement clock, advancing
a natural ordinal even when the contribution is zero. The final row posts both
totals on a separate summary channel. Intermediate sums carry no public ceiling.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

/-- A retirement clock in native three-limb order, the source kind and WRITE route,
and the concrete byte address or unpadded host length identifying this occurrence. -/
structure Source (F : Type) where
  /-- Incoming clock of the retiring instruction. -/
  clock : fields 3 F
  /-- Tag distinguishing the original RAM and host source roles. -/
  kind : F
  /-- Classified WRITE destination tag, or zero for HINT_READ. -/
  route : F
  /-- RAM address or unpadded host length carried by this source. -/
  detail : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Source

/-- Authenticated consumption and production by one actual source. -/
structure Contribution (F : Type) where
  /-- Physical publisher key and retirement clock of this contribution. -/
  source : Source F
  /-- Encoded bytes removed by this contribution. -/
  consumed : fields 3 F
  /-- Encoded bytes added by this contribution. -/
  produced : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Contribution

/-- The number of contributions and both byte totals for a single retirement. -/
structure Prefix (F : Type) where
  /-- Incoming clock of the retiring instruction. -/
  clock : fields 3 F
  /-- Number of source contributions accounted for at this clock. -/
  count : fields 3 F
  /-- Total bytes consumed by the prefix at this clock. -/
  consumed : fields 3 F
  /-- Total bytes produced by the prefix at this clock. -/
  produced : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Prefix

/-- Every real RAM or host source produces one receipt, including a value-preserving transfer. -/
@[expose] def contributionChannel {p : ℕ} : Channel (ZMod p) Contribution where
  name := "sp1.native.boundary_payload_contribution"
  Guarantees _ _ := True

/-- Successive prefixes at the same retirement clock. -/
@[expose] def prefixChannel {p : ℕ} : Channel (ZMod p) Prefix where
  name := "sp1.native.boundary_payload_prefix"
  Guarantees _ _ := True

/-- One terminal prefix demands an atomic update of the complete payload. -/
@[expose] def summaryChannel {p : ℕ} : Channel (ZMod p) Prefix where
  name := "sp1.native.boundary_payload_summary"
  Guarantees _ _ := True

/-- Each active row either advances its private prefix or finishes the retirement. -/
structure Part (F : Type) where
  /-- The original signed contribution consumed by this prefix step. -/
  receipt : Contribution F
  /-- Accumulated contribution count and byte totals before this row. -/
  before : Prefix F
  /-- Accumulated number of contributions after this row. -/
  nextCount : fields 3 F
  /-- Accumulated consumed bytes after this row. -/
  nextConsumed : fields 3 F
  /-- Accumulated produced bytes after this row. -/
  nextProduced : fields 3 F
  /-- One when another part follows at this clock. -/
  more : F
  /-- One when this part closes the retirement and issues its summary. -/
  last : F
deriving ProvableStruct
provable_struct_eval_lemmas Part

/-- Exactly one outgoing role is selected by every live row. -/
@[expose] def Part.active {F} [Add F] (r : Part F) := r.more + r.last

/-- Every state and summary interaction uses the clock of the genuine source occurrence. -/
@[expose] def Part.next {F} (r : Part F) : Prefix F :=
  ⟨r.receipt.source.clock,r.nextCount,r.nextConsumed,r.nextProduced⟩

/-- All three additions stay within the unsigned address representation. -/
@[expose] def Part.advance {F} [Add F] [Zero F] (r : Part F) : AddressSum.Inputs F :=
  ⟨r.before.count,#v[r.active,0,0],r.nextCount⟩
/-- Unsigned addition checking the next accumulated consumed-byte total. -/
@[expose] def Part.addConsumed {F} (r : Part F) : AddressSum.Inputs F :=
  ⟨r.before.consumed,r.receipt.consumed,r.nextConsumed⟩
/-- Unsigned addition checking the next accumulated produced-byte total. -/
@[expose] def Part.addProduced {F} (r : Part F) : AddressSum.Inputs F :=
  ⟨r.before.produced,r.receipt.produced,r.nextProduced⟩

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The cursor's clock, order and sums are checked through the actual native adder. -/
@[expose] def partMain (r : Var Part (ZMod p)) : Circuit (ZMod p) Unit := do
  assertBool r.more
  assertBool r.last
  assertBool r.active
  r.before.clock === r.receipt.source.clock
  assertion AddressSum.circuit r.advance
  assertion AddressSum.circuit r.addConsumed
  assertion AddressSum.circuit r.addProduced
  contributionChannel.pullIf r.active r.receipt
  prefixChannel.pullIf r.active r.before
  prefixChannel.pushIf r.more r.next
  summaryChannel.pushIf r.last r.next

instance partElaborated : ElaboratedCircuit (ZMod p) Part unit partMain := by elaborate_circuit

/-- An unconditional local row description, including inert padding. -/
@[expose] def Part.Valid (r : Part (ZMod p)) : Prop :=
  IsBool r.more ∧ IsBool r.last ∧ IsBool r.active ∧ r.before.clock = r.receipt.source.clock ∧
    AddressSum.Spec r.advance ∧ AddressSum.Spec r.addConsumed ∧ AddressSum.Spec r.addProduced

/-- Bundled receiver for a single term in a transaction's signed byte change. -/
@[expose] def partCircuit : GeneralFormalCircuit (ZMod p) Part unit where
  name := (contributionChannel (p := p)).name
  main := partMain
  elaborated := partElaborated
  computableWitnesses := by computable_witnesses [Part.active,Part.advance,Part.addConsumed,Part.addProduced,Part.next]
  Spec r _ _ := r.Valid
  ProverAssumptions r _ _ := r.Valid
  channelsWithRequirements := [contributionChannel.toRaw,prefixChannel.toRaw,summaryChannel.toRaw]
  soundness := by
    circuit_proof_start [partMain,Part.Valid,Part.active,Part.advance,Part.addConsumed,Part.addProduced,
      AddressSum.circuit,contributionChannel,prefixChannel,summaryChannel]
    tauto
  completeness := by
    circuit_proof_start [partMain,Part.Valid,Part.active,Part.advance,Part.addConsumed,Part.addProduced,
      AddressSum.circuit,contributionChannel,prefixChannel,summaryChannel]
    tauto

/-- Demand uses the actual source identity, so distinct words of one HINT_READ can select
different positions even when both of their byte counts are the same. -/
@[expose] def partComponent : Component (ZMod p) where
  circuit := partCircuit
  generation := Witgen.HintIndex.unitDemandKeys (contributionChannel (p := p)).name contributionChannel .push
    (fun m => [m.source.clock[0].val,m.source.clock[1].val,m.source.clock[2].val,
      m.source.kind.val,m.source.route.val,m.source.detail[0].val,m.source.detail[1].val,m.source.detail[2].val])
    Part.receipt Part.active

end SP1Clean.BoundaryPayload
