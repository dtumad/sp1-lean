import SP1Clean.Native.Operations.BoundaryPayloadStep
import ToClean.Air.HintIndex
import Clean.Air.FlatComponent

/-! # Grouping authenticated payload changes at retirement

One unit receipt names an actual RAM transfer or a host call. A private cursor
accumulates consumed and produced bytes at the same retirement clock, advancing
a natural ordinal even when the contribution is zero. The final row posts both
totals on a separate summary channel. Intermediate sums carry no public ceiling.
-/

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

/-- A retirement clock in native three-limb order, the source kind and WRITE route,
and the concrete byte address or unpadded host length identifying this occurrence. -/
structure Source (F : Type) where
  clock : fields 3 F
  kind : F
  route : F
  detail : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Source

/-- Authenticated consumption and production by one actual source. -/
structure Contribution (F : Type) where
  source : Source F
  consumed : fields 3 F
  produced : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Contribution

/-- The number of contributions and both byte totals for a single retirement. -/
structure Prefix (F : Type) where
  clock : fields 3 F
  count : fields 3 F
  consumed : fields 3 F
  produced : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Prefix

/-- Every real RAM or host source produces one receipt, including a value-preserving transfer. -/
def contributionChannel {p : ℕ} : Channel (ZMod p) Contribution where
  name := "sp1.native.boundary_payload_contribution"
  Guarantees _ _ := True

/-- Successive prefixes at the same retirement clock. -/
def prefixChannel {p : ℕ} : Channel (ZMod p) Prefix where
  name := "sp1.native.boundary_payload_prefix"
  Guarantees _ _ := True

/-- One terminal prefix demands an atomic update of the complete payload. -/
def summaryChannel {p : ℕ} : Channel (ZMod p) Prefix where
  name := "sp1.native.boundary_payload_summary"
  Guarantees _ _ := True

/-- Each active row either advances its private prefix or finishes the retirement. -/
structure Part (F : Type) where
  receipt : Contribution F
  before : Prefix F
  nextCount : fields 3 F
  nextConsumed : fields 3 F
  nextProduced : fields 3 F
  more : F
  last : F
deriving ProvableStruct
provable_struct_eval_lemmas Part

/-- Exactly one outgoing role is selected by every live row. -/
def Part.active {F} [Add F] (r : Part F) := r.more + r.last

/-- Every state and summary interaction uses the clock of the genuine source occurrence. -/
def Part.next {F} (r : Part F) : Prefix F :=
  ⟨r.receipt.source.clock,r.nextCount,r.nextConsumed,r.nextProduced⟩

/-- All three additions stay within the unsigned address representation. -/
def Part.advance {F} [Add F] [Zero F] (r : Part F) : AddressSum.Inputs F :=
  ⟨r.before.count,#v[r.active,0,0],r.nextCount⟩
def Part.addConsumed {F} (r : Part F) : AddressSum.Inputs F :=
  ⟨r.before.consumed,r.receipt.consumed,r.nextConsumed⟩
def Part.addProduced {F} (r : Part F) : AddressSum.Inputs F :=
  ⟨r.before.produced,r.receipt.produced,r.nextProduced⟩

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The cursor's clock, order and sums are checked through the actual native adder. -/
def partMain (r : Var Part (ZMod p)) : Circuit (ZMod p) Unit := do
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
def Part.Valid (r : Part (ZMod p)) : Prop :=
  IsBool r.more ∧ IsBool r.last ∧ IsBool r.active ∧ r.before.clock = r.receipt.source.clock ∧
    AddressSum.Spec r.advance ∧ AddressSum.Spec r.addConsumed ∧ AddressSum.Spec r.addProduced

/-- Bundled receiver for a single term in a transaction's signed byte change. -/
def partCircuit : GeneralFormalCircuit (ZMod p) Part unit where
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
def partComponent : Component (ZMod p) where
  circuit := partCircuit
  generation := Witgen.HintIndex.unitDemandKeys (contributionChannel (p := p)).name contributionChannel .push
    (fun m => [m.source.clock[0].val,m.source.clock[1].val,m.source.clock[2].val,
      m.source.kind.val,m.source.route.val,m.source.detail[0].val,m.source.detail[1].val,m.source.detail[2].val])
    Part.receipt Part.active

end SP1Clean.BoundaryPayload
