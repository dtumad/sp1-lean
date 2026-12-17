module

public import SP1Clean.Native.Operations.BoundaryPayloadParts
public import SP1Clean.Native.Operations.ClockParts
public import SP1Clean.Native.Operations.WriteRouteFlags

/-! # Host contributions at the authentic HINT_READ and WRITE headers

HINT_READ removes its length prefix and its actual unpadded payload. A stream
WRITE appends its guest byte count, a direct hint also adds its length prefix,
and a hook consumes the eight-byte header of its pending reply's buffer list.
Each row emits exactly one contribution at the retirement's canonical clock.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration WriteEffects

/-- The two installed headers use different clock encodings. Both carry the unpadded length. -/
structure HostHeader (F : Type) where
  /-- One for a HINT_READ header and zero for a WRITE header. -/
  hint : F
  /-- Incoming clock of the retiring instruction. -/
  clock : fields 3 F
  /-- Classified WRITE destination tag, or zero for HINT_READ. -/
  route : F
  /-- Unpadded byte length of the guest buffer or popped hint item. -/
  length : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas HostHeader

/-- A single authenticated source for each WRITE or HINT_READ retirement. -/
@[expose] def headerChannel {p : ℕ} : Channel (ZMod p) HostHeader where
  name := "sp1.native.boundary_payload_host"
  Guarantees _ _ := True

/-- The two sums are bound to this call's own route and length. -/
structure Host (F : Type) where
  /-- One for a HINT_READ header and zero for a WRITE header. -/
  hint : F
  /-- Incoming clock of the retiring instruction. -/
  clock : ClockParts F
  /-- Classified WRITE destination tag, or zero for HINT_READ. -/
  route : F
  /-- Unpadded byte length of the guest buffer or popped hint item. -/
  length : fields 3 F
  /-- Encoded host bytes removed by this call. -/
  consumed : fields 3 F
  /-- Encoded host bytes added by this call. -/
  produced : fields 3 F
  /-- One for an occupied physical row and zero for padding. -/
  active : F
deriving ProvableStruct
provable_struct_eval_lemmas Host

/-- Multiply every limb by a physical activity selector. -/
@[expose] def Host.scaleLength {F} [Mul F] (s : F) (a : fields 3 F) : fields 3 F := #v[s*a[0],s*a[1],s*a[2]]

private def choose {F} [Add F] [Sub F] [Mul F] (s : F) (x y : fields 3 F) : fields 3 F :=
  #v[y[0]+s*(x[0]-y[0]), y[1]+s*(x[1]-y[1]), y[2]+s*(x[2]-y[2])]

/-- HINT_READ stamps its two original 24-bit bus limbs. WRITE supplies three native clock limbs. -/
def Host.header {F} [Add F] [Sub F] [Mul F] [Zero F] [OfNat F 256] [OfNat F 65536] (r : Host F) : HostHeader F :=
  ⟨r.hint,choose r.hint #v[r.clock.low24,r.clock.high24,0] r.clock.address,r.route,r.length⟩

/-- RAM uses kind zero, WRITE uses one and HINT_READ uses two. -/
@[expose] def Host.receipt {F} [Add F] [Mul F] [One F] [OfNat F 256] (r : Host F) : Contribution F :=
  ⟨⟨r.clock.address,1+r.hint,r.route,r.length⟩,r.consumed,r.produced⟩

/-- A hint read removes its bytes and a header. A hook removes only a header. -/
@[expose] def Host.spent {F} [Add F] [Sub F] [Mul F] [Zero F] [One F] [OfNat F 8] (r : Host F) (flags : DispatchFlags F) : AddressSum.Inputs F :=
  ⟨Host.scaleLength r.hint r.length,#v[8*(r.hint+(1-r.hint)*flags.hook),0,0],r.consumed⟩

/-- One exact length-bearing stream or direct-hint payload and its possible length prefix. -/
@[expose] def Host.made {F} [Add F] [Sub F] [Mul F] [Zero F] [One F] [OfNat F 8] (r : Host F) (flags : DispatchFlags F) : AddressSum.Inputs F :=
  ⟨Host.scaleLength ((1-r.hint)*(flags.stdout+flags.stderr+flags.publicOutput+flags.direct)) r.length,
    #v[8*(1-r.hint)*flags.direct,0,0],r.produced⟩

variable {p : ℕ} [Fact p.Prime] [Fact (2^24 < p)]
local instance : Fact (2^17 < p) := ⟨by have := Fact.out (p := 2^24 < p); omega⟩

/-- Use the released WRITE route classification, including every hook. -/
@[expose] def hostMain (r : Var Host (ZMod p)) : Circuit (ZMod p) Unit := do
  assertBool r.active
  assertBool r.hint
  assertion ClockParts.circuit r.clock
  assertion WordRangeCheck.circuit (Address.asWord r.length)
  let flags ← flagsCircuit r.route
  assertion AddressSum.circuit (r.spent flags)
  assertion AddressSum.circuit (r.made flags)
  headerChannel.pullIf r.active r.header
  contributionChannel.pushIf r.active r.receipt

instance hostElaborated : ElaboratedCircuit (ZMod p) Host unit hostMain := by elaborate_circuit

omit [Fact (2^24 < p)] in
/-- The raw HINT_READ header uses its two original bus clock limbs. -/
theorem Host.header_hint (r : Host (ZMod p)) (read : r.hint = 1) :
    r.header = ⟨1,#v[r.clock.low24,r.clock.high24,0],r.route,r.length⟩ := by
  simp [Host.header,choose,read,circuit_norm]

omit [Fact (2^24 < p)] in
/-- The original WRITE header already uses the three-limb canonical clock. -/
theorem Host.header_write (r : Host (ZMod p)) (write : r.hint = 0) :
    r.header = ⟨0,r.clock.address,r.route,r.length⟩ := by
  simp only [Host.header,choose,write,zero_mul,add_zero]
  congr 1

/-- The clock, actual byte length, and both nonwrapping signed contributions are determined locally. -/
@[expose] def Host.Valid (r : Host (ZMod p)) : Prop :=
  IsBool r.active ∧ IsBool r.hint ∧ r.clock.Bounded ∧ Address.Bounded r.length ∧
    AddressSum.Spec (r.spent (flagsFor r.route)) ∧ AddressSum.Spec (r.made (flagsFor r.route))

omit [Fact (2^24 < p)] in
/-- Evaluating the published host header commutes with choosing its physical clock encoding. -/
theorem Host.eval_header (env : Environment (ZMod p)) (r : Var Host (ZMod p)) :
    ProvableStruct.Clean.eval env r.header = (eval env r).header := by
  simp only [Host.header,choose,ClockParts.low24,ClockParts.high24,ClockParts.address,circuit_norm]

omit [Fact (2^24 < p)] in
private theorem eval_spent (env : Environment (ZMod p)) (r : Var Host (ZMod p)) (g : Var DispatchFlags (ZMod p)) :
    ProvableStruct.Clean.eval env (r.spent g) = (eval env r).spent (eval env g) := by simp only [Host.spent,Host.scaleLength,DispatchFlags.hook,circuit_norm]

omit [Fact (2^24 < p)] in
private theorem eval_made (env : Environment (ZMod p)) (r : Var Host (ZMod p)) (g : Var DispatchFlags (ZMod p)) :
    ProvableStruct.Clean.eval env (r.made g) = (eval env r).made (eval env g) := by simp only [Host.made,Host.scaleLength,circuit_norm]

omit [Fact (2^24 < p)] in
private theorem eval_asWord (env : Environment (ZMod p)) (a : fields 3 (Expression (ZMod p))) :
    eval env (Address.asWord a) = Address.asWord (eval env a) := by simp only [Address.asWord,circuit_norm]

/-- Formal row covering zero-length calls, ignored writes and hook transfers independently of reply size. -/
@[expose] def hostCircuit : GeneralFormalCircuit (ZMod p) Host unit where
  name := (headerChannel (p := p)).name
  main := hostMain
  elaborated := hostElaborated
  computableWitnesses := by computable_witnesses [Host.spent,Host.made,Host.header,Host.receipt,Host.scaleLength,choose,
    ClockParts.low24,ClockParts.high24,ClockParts.address,DispatchFlags.hook,Address.asWord]
  Spec r _ _ := r.Valid
  ProverAssumptions r _ _ := r.Valid
  channelsWithRequirements := [headerChannel.toRaw,contributionChannel.toRaw]
  soundness := by
    circuit_proof_start [hostMain,Host.Valid,ClockParts.circuit,flagsCircuit,AddressSum.circuit,
      WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,eval_asWord,eval_spent,eval_made,headerChannel,contributionChannel]
    obtain ⟨bit,hint,clock,word,route,spent,made⟩ := h_holds
    rw [route] at spent made
    exact ⟨⟨bit,hint,clock,Address.bounded_of_isU64_asWord word,spent,made⟩,bit⟩
  completeness := by
    circuit_proof_start [hostMain,Host.Valid,ClockParts.circuit,flagsCircuit,AddressSum.circuit,
      WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,eval_asWord,eval_spent,eval_made,headerChannel,contributionChannel]
    obtain ⟨bit,hint,clock,length,spent,made⟩ := h_assumptions
    rw [h_env]
    exact ⟨bit,hint,clock,Address.isU64_asWord length,spent,made⟩

/-- Each physical header generates one checked row keyed by its actual source kind, route and clock. -/
@[expose] def hostComponent : Component (ZMod p) where
  circuit := hostCircuit
  generation := Witgen.HintIndex.unitDemandKeys (headerChannel (p := p)).name headerChannel .push
    (fun m => [m.hint.val,m.clock[0].val,m.clock[1].val,m.clock[2].val,m.route.val]) Host.header Host.active

end SP1Clean.BoundaryPayload
