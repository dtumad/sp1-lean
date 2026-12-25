module

public import SP1Clean.Native.Operations.BoundaryPayloadParts
public import SP1Clean.Native.Operations.BoundaryPayloadWord
public import SP1Clean.Native.Operations.ClockParts
public import SP1Clean.FormalModel.Contracts.HostRamAccess

/-! # RAM contributions to the complete live payload

The table receives the full old and new word at the same aligned cell. Its
timestamp is that of the retiring instruction, before the post-write Memory
microstep. Both word populations are computed inside the row.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

/-- Both ordinary ports and HINT_READ ports use the existing complete RAM-transfer message. -/
@[expose] def ramChannel {p : ℕ} : Channel (ZMod p) HostRamAccessChip.Message where
  name := "sp1.native.boundary_payload_ram"
  Guarantees _ _ := True

/-- The clock's shared chunks convert the real Memory timestamp into the retirement cursor. -/
structure Ram (F : Type) where
  /-- Incoming clock of the retiring instruction. -/
  clock : ClockParts F
  /-- Aligned RAM byte address of the original Memory interaction. -/
  address : fields 3 F
  /-- Architectural word displaced by this transfer. -/
  prior : Word F
  /-- Architectural word posted by this transfer. -/
  next : Word F
  /-- One for an occupied physical row and zero for padding. -/
  active : F
deriving ProvableStruct
provable_struct_eval_lemmas Ram

/-- The two bus limbs and both authentic words reconstruct the demanded transfer. -/
@[expose] def Ram.transfer {F} [Add F] [Mul F] [OfNat F 256] [OfNat F 65536] (r : Ram F) : HostRamAccessChip.Message F :=
  ⟨r.clock.high24,r.clock.low24,r.address[0],r.address[1],r.address[2],r.prior,r.next⟩

/-- Source kind zero is a complete RAM transfer. The concrete address distinguishes
all touched words of one retirement. -/
@[expose] def Ram.receipt {F} [Add F] [Mul F] [Zero F] [OfNat F 256] (r : Ram F) (old new : F) : Contribution F :=
  ⟨⟨r.clock.address,0,0,r.address⟩,#v[old,0,0],#v[new,0,0]⟩

variable {p : ℕ} [Fact p.Prime] [Fact (2^24 < p)]

/-- The old and new byte counts share the same raw transfer and event clock. -/
@[expose] def ramMain (r : Var Ram (ZMod p)) : Circuit (ZMod p) (Var Contribution (ZMod p)) := do
  assertBool r.active
  assertion ClockParts.circuit r.clock
  let old ← WordCount.circuit r.prior
  let new ← WordCount.circuit r.next
  let receipt := r.receipt old new
  ramChannel.pullIf r.active r.transfer
  contributionChannel.pushIf r.active receipt
  return receipt

instance ramElaborated : ElaboratedCircuit (ZMod p) Ram Contribution ramMain := by elaborate_circuit

/-- The emitted payload carries precisely the nonzero-byte counts of both architectural words. -/
@[expose] def ramCircuit : GeneralFormalCircuit (ZMod p) Ram Contribution where
  name := (ramChannel (p := p)).name
  main := ramMain
  elaborated := ramElaborated
  computableWitnesses := by computable_witnesses [Ram.transfer,Ram.receipt,ClockParts.low24,ClockParts.high24,ClockParts.address]
  Spec r o _ := IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64 ∧
    o = r.receipt (WordCount.count r.prior.toBitVec64) (WordCount.count r.next.toBitVec64)
  ProverAssumptions r _ _ := IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64
  channelsWithRequirements := [ramChannel.toRaw,contributionChannel.toRaw]
  soundness := by
    circuit_proof_start [ramMain,Ram.receipt,ClockParts.address,ClockParts.circuit,WordCount.circuit,ramChannel,contributionChannel]
    obtain ⟨bit,clock,⟨prior,old⟩,next,new⟩ := h_holds
    exact ⟨⟨bit,clock,prior,next,by simp [old,new]⟩,by tauto⟩
  completeness := by
    circuit_proof_start [ramMain,ClockParts.circuit,WordCount.circuit,ramChannel,contributionChannel]
    exact h_assumptions

/-- One demand row per actual transfer. Repeated value pairs at different cells stay distinct. -/
@[expose] def ramComponent : Component (ZMod p) where
  circuit := ramCircuit
  generation := Witgen.HintIndex.unitDemandKeys (ramChannel (p := p)).name ramChannel .push
    (fun m => [m.clk_high.val,m.clk_low.val,m.addr0.val,m.addr1.val,m.addr2.val]) Ram.transfer Ram.active

/-- The canonical RAM row for a real two-limb source timestamp. -/
@[expose] def Ram.encode (m : HostRamAccessChip.Message (ZMod p)) : Ram (ZMod p) :=
  ⟨ClockParts.split m.clk_high m.clk_low,#v[m.addr0,m.addr1,m.addr2],m.previous,m.current,1⟩

/-- The compiler's split preserves the original transfer and its complete retirement timestamp. -/
theorem Ram.encode_transfer (m : HostRamAccessChip.Message (ZMod p)) (hi : m.clk_high.val < 2^24) (lo : m.clk_low.val < 2^24) :
    (Ram.encode m).transfer = m ∧ (Ram.encode m).clock.Bounded ∧
      Address.toNat (Ram.encode m).clock.address = Semantics.clkNat m.clk_high m.clk_low := by
  obtain ⟨bounded,high,low⟩ := ClockParts.split_spec _ _ hi lo
  exact ⟨by cases m; simp only [Ram.encode,Ram.transfer,circuit_norm,high,low],bounded,
    ((ClockParts.split m.clk_high m.clk_low).time bounded).trans (by rw [high,low])⟩

end SP1Clean.BoundaryPayload
