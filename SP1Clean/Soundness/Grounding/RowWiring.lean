module

public import SP1Clean.Soundness.RowSoundness
public import SP1Clean.Soundness.TypedTimeContracts
public import SP1Clean.Soundness.AlignedCarrier

/-! # Row wiring and access times

A row connects its committed effects to the State and Memory channels.
The register and memory families use the same five possible push roles.
Each role records its exact timing and the frame obligation needed to
transport grounded values through the Sail step.
-/

public section

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Semantics
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-! ## View-level State message projections -/

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- The pull message denoted by a view recombines to the view's receive-side 64-bit pc. -/
theorem pcBits_statePullOfView (view : Trace.RowView (ZMod p)) :
    StateMsg.pcBits (statePullOfView view) = rcvPcOf (stateAccess view) := by
  simp [StateMsg.pcBits, Semantics.pcBits, statePullOfView, rcvPcOf, pcBitsOfVals, stateAccess]

omit [Fact (2 ^ 17 < p)] in
/-- The push message denoted by a view recombines to the view's send-side 64-bit pc. -/
theorem pcBits_statePushOfView (view : Trace.RowView (ZMod p)) :
    StateMsg.pcBits (statePushOfView view) = sndPcOf (stateAccess view) := by
  simp [StateMsg.pcBits, Semantics.pcBits, statePushOfView, sndPcOf, pcBitsOfVals, stateAccess]

/-! ## The advance payload, named -/

/-- The proposition carried by a migrated `ChipKind.advance` field (definitionally the `PLift`
content).  Naming it lets the adapter theorems take the payload as an ordinary hypothesis. -/
@[expose] def ChipKind.AdvancePayload (kind : ChipKind p) : Prop :=
  ∀ (inp : kind.Inputs (ZMod p)) (cols : kind.Cols (ZMod p)) (data : ProverData (ZMod p))
      (prog : Semantics.GuestProgram) (s : SailState),
    (kind.view inp cols).is_real = 1 →
    kind.chipSpec inp cols data →
    Semantics.SailConfigured s → Semantics.RomLoaded prog s →
    s.regs.get? Register.PC = some (Soundness.rcvPcOf (stateAccess (kind.view inp cols))) →
    Soundness.ValueOperandsBound (kind.view inp cols) s →
    Semantics.decodedInROM prog (programAccess (kind.view inp cols)).toRow →
    kind.advanceReady inp cols prog s →
    ∃ s', Semantics.SailStep s s' ∧ Soundness.RowEffect prog (kind.view inp cols) s s'

/-- Extract the named payload from a migrated registry entry. -/
theorem ChipKind.advancePayload_of_migrated {kind : ChipKind p}
    (migrated : kind.advance.isSome = true) : kind.AdvancePayload := by
  obtain ⟨payload, -⟩ := Option.isSome_iff_exists.mp migrated
  exact payload.down

/-! ## The per-row wiring bundle -/

/-- Every ordinary Memory pull carried by a row agrees with the corresponding location in the
live Sail state at the beginning of that row.  Unlike `ValueOperandsBound` and
`SourceAValueBound`, this predicate is location-generic: load/store readiness and RAM-cell update
proofs consume its RAM cases, while register-only chips may ignore it.

This is not a new assumption.  `advance_at` and `memoryPullsBound_of_grounded` derive it from the
timed grounding currency together with `RowWiring.readTime`. -/
@[expose] def MemoryPullsBound (rf : Semantics.RowFacts p) (state : SailState) : Prop :=
  ∀ mp ∈ rf.memPulls,
    locContent state (MemoryMsg.locOf mp.1) = some (Word.toBitVec64 mp.1.value)

/-- An early read-back, a register write, an unchanged register at the write slot,
a zeroed x0 result, or an aligned RAM update. RAM read-backs require an unchanged
memory frame. A store instead supplies the result of the full cell update. -/
@[expose] def ClassifiedPush (view : Trace.RowView (ZMod p)) (rf : Semantics.RowFacts p)
    (m : MemoryMsg (ZMod p)) : Prop :=
  (∃ mp ∈ rf.memPulls, MemoryMsg.locOf m = MemoryMsg.locOf mp.1 ∧ m.value = mp.1.value ∧
    StateMsg.timeNat rf.statePull ≤ MemoryMsg.timeNat m ∧
    MemoryMsg.timeNat m < StateMsg.timeNat rf.statePull + 4 ∧
    (∀ cell : RamCell, MemoryMsg.locOf m = MemLoc.ram cell →
      view.commit.memWrite = none)) ∨
  (view.commit.writesReg = true ∧ MemoryMsg.isU64 m ∧
    (∃ index : BitVec 5, MemoryMsg.locOf m = MemLoc.reg index ∧
      (index.toNat : ZMod p) = view.adapter.op_a) ∧
    m.value = view.rdWrite ∧
    MemoryMsg.timeNat m = StateMsg.timeNat rf.statePull + 4) ∨
  (view.commit.writesReg = false ∧
    ∃ mp ∈ rf.memPulls, (∃ index : BitVec 5, MemoryMsg.locOf m = MemLoc.reg index) ∧
      MemoryMsg.locOf m = MemoryMsg.locOf mp.1 ∧ m.value = mp.1.value ∧
      MemoryMsg.timeNat m = StateMsg.timeNat rf.statePull + 4) ∨
  (view.commit.writesReg = false ∧ MemoryMsg.isU64 m ∧
    MemoryMsg.locOf m = MemLoc.reg 0#5 ∧ Word.toBitVec64 m.value = 0 ∧
    MemoryMsg.timeNat m = StateMsg.timeNat rf.statePull + 4) ∨
  (∃ cell : RamCell, MemoryMsg.isU64 m ∧ MemoryMsg.locOf m = MemLoc.ram cell ∧
    MemoryMsg.timeNat m = StateMsg.timeNat rf.statePull + 1 ∧
    ∀ {program : GuestProgram} {s s' : SailState},
      RowEffect program view s s' → MemoryPullsBound rf s →
        locContent s' (MemLoc.ram cell) = some (Word.toBitVec64 m.value))

/-- **The per-row message ↔ view correspondence** consumed by the adapter.  `view` is the row view
the chip's `advance` payload speaks about; `rf` is the row's semantic bus record.  All time facts
are already ℕ-decoded (the field → ℕ step is the wiring producer's obligation, from the CPUState
byte bounds).  `push_classified` sorts every Memory push into a safe pre-effect read-back, one of
the register-axis roles, or a genuine RAM-cell write at `+1`; `write_push` additionally asserts the
register write push is *present* whenever the row commits a register write — the one
completeness-of-emission fact balance does not force.  `ram_frame` is the orthogonal semantic
obligation that a row preserves a RAM cell whenever all of that cell's pushes agree with its
incoming value. -/
structure RowWiring (view : Trace.RowView (ZMod p)) (rf : Semantics.RowFacts p) : Prop where
  /-- The record's state pull is the view's canonical pull message. -/
  statePull_eq : rf.statePull = statePullOfView view
  /-- The record's state push is the view's canonical push message. -/
  statePush_eq : rf.statePush = statePushOfView view
  /-- The ℕ-decoded eight-tick clock step. -/
  time8 : StateMsg.timeNat rf.statePush = StateMsg.timeNat rf.statePull + 8
  /-- Every pull is read at the row's window start (the ordinary currency point). -/
  readTime : ∀ mp ∈ rf.memPulls, mp.2 = StateMsg.timeNat rf.statePull
  /-- The adapter's `op_a` prior value is carried by an exact register pull.  Register-writing
  chips use it only to maintain the Memory permutation; Branch, Store, and `rd = x0` rows consume
  it as a genuine source operand. -/
  opA_pull : ∀ index : BitVec 5, (index.toNat : ZMod p) = view.adapter.op_a →
    ∃ mp ∈ rf.memPulls, MemoryMsg.locOf mp.1 = MemLoc.reg index ∧
      mp.1.value = view.adapter.op_a_memory.prev_value
  /-- A register `op_b` source operand is carried by one of the row's pulls. -/
  opB_pull : ∀ index : BitVec 5, view.adapter.imm_b = 0 →
    (index.toNat : ZMod p) = view.adapter.op_b[0] →
    ∃ mp ∈ rf.memPulls, MemoryMsg.locOf mp.1 = MemLoc.reg index ∧
      mp.1.value = view.adapter.op_b_memory.prev_value
  /-- A register `op_c` source operand is carried by one of the row's pulls. -/
  opC_pull : ∀ index : BitVec 5, view.adapter.imm_c = 0 →
    (index.toNat : ZMod p) = view.adapter.op_c[0] →
    ∃ mp ∈ rf.memPulls, MemoryMsg.locOf mp.1 = MemLoc.reg index ∧
      mp.1.value = view.adapter.op_c_memory.prev_value
  /-- On a register-writing row, the `op_a` write push is present in the push list. -/
  write_push : view.commit.writesReg = true →
    ∀ index : BitVec 5, (index.toNat : ZMod p) = view.adapter.op_a →
    ∃ m ∈ rf.memPushes, MemoryMsg.locOf m = MemLoc.reg index ∧ m.value = view.rdWrite
  /-- Every emitted push has a supported role. Offsets below four exclude both
  kinds of silent destination. A source read at offset four must match a prior
  register pull. A zeroed destination instead proves the architectural x0 value. -/
  push_classified : ∀ m ∈ rf.memPushes, ClassifiedPush view rf m
  /-- Every push carries a well-formed 24-bit access timestamp — the `MemoryMsg.ClkBound` half of
  the memory channel's `Guarantees`, and the timestamp conjunct of the pushed record's
  `LocalMemTruth`.  Its producer reads it off the row's own `CPUState` clock byte bounds: every push
  sits at `clk_low + δ` with `δ ≤ 4`, so `Channels.MemoryMsg.clkBound_of_cpuState_bounds` applies.
  It is *not* derivable from `push_classified`: that arm only relates a push's decoded ℕ time to the
  window start, which says nothing about the raw field limb the channel constrains. -/
  push_clkBound : ∀ m ∈ rf.memPushes, Channels.MemoryMsg.ClkBound m
  /-- The row preserves the value of a RAM cell whenever every push to that cell agrees with the
  incoming value.  For a non-store this follows from `RowEffect.mem`'s frame branch.  For a store,
  the written cell is discharged by its fifth-arm full-cell update theorem and every other
  canonical cell by disjointness of aligned 8-byte cells. -/
  ram_frame : ∀ {program : GuestProgram} {s s' : SailState},
    RowEffect program view s s' → MemoryPullsBound rf s →
      ∀ (cell : RamCell) (v : Word (ZMod p)),
        (∀ m ∈ rf.memPushes, MemoryMsg.locOf m = MemLoc.ram cell → m.value = v) →
        locContent s (MemLoc.ram cell) = some (Word.toBitVec64 v) →
        locContent s' (MemLoc.ram cell) = some (Word.toBitVec64 v)

/-! ## Firing the payload at the pulled state -/

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- RAM words are untouched by a pointwise memory frame. -/
theorem locContent_ram_congr {s s' : SailState}
    (frame : ∀ a : ℕ, s'.mem.get? a = s.mem.get? a) (cell : RamCell) :
    locContent s' (MemLoc.ram cell) = locContent s (MemLoc.ram cell) := by
  simp only [locContent, ramWord64?, frame]

/-! ## Access times and register messages -/

section RType

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 17 < p)] in
/-- The two CPUState byte bounds decode any small field clock increment as an exact ℕ increment —
the `+ 2`/`+ 3`/`+ 4` effect-slot generalization of
`TimeExtraction.clkNat_add_eight_of_cpuState_bounds`. -/
theorem clkNat_add_delta_of_cpuState_bounds (clkHigh clk0 clk1 delta : ZMod p) (k : ℕ)
    (hdelta : delta.val = k) (hk : k ≤ 8)
    (clk0Bound : ((clk0 - 1) * (8 : ZMod p)⁻¹).val < 2 ^ 13)
    (clk1Bound : clk1.val < 2 ^ 8) :
    clkNat clkHigh (clk0 + clk1 * 65536 + delta) =
      clkNat clkHigh (clk0 + clk1 * 65536) + k := by
  let scaled := (clk0 - 1) * (8 : ZMod p)⁻¹
  have eightNe : (8 : ZMod p) ≠ 0 := val_8_ne_zero
  have scaledBound : scaled.val < 2 ^ 13 := clk0Bound
  have reconstruct : scaled * 8 + 1 = clk0 := by
    dsimp only [scaled]
    rw [mul_assoc, inv_mul_cancel₀ eightNe, mul_one]
    ring_nf
  have scaledMulLt : scaled.val * (8 : ZMod p).val < p := by
    rw [val_8_zmod_p]
    have := Fact.out (p := 2 ^ 25 < p)
    omega
  have scaledMulVal : (scaled * 8).val = scaled.val * 8 := by
    rw [ZMod.val_mul_of_lt scaledMulLt, val_8_zmod_p]
  have clk0AddLt : (scaled * 8).val + (1 : ZMod p).val < p := by
    rw [scaledMulVal, ZMod.val_one]
    have := Fact.out (p := 2 ^ 25 < p)
    omega
  have clk0Val : clk0.val = scaled.val * 8 + 1 := by
    calc
      clk0.val = (scaled * 8 + 1).val := congrArg ZMod.val reconstruct.symm
      _ = (scaled * 8).val + (1 : ZMod p).val := ZMod.val_add_of_lt clk0AddLt
      _ = scaled.val * 8 + 1 := by rw [scaledMulVal, ZMod.val_one]
  have highLimbMulLt : clk1.val * (65536 : ZMod p).val < p := by
    rw [val_65536_zmod_p]
    have := Fact.out (p := 2 ^ 25 < p)
    omega
  have highLimbVal : (clk1 * 65536).val = clk1.val * 65536 := by
    rw [ZMod.val_mul_of_lt highLimbMulLt, val_65536_zmod_p]
  have lowAddLt : clk0.val + (clk1 * 65536).val < p := by
    rw [clk0Val, highLimbVal]
    have := Fact.out (p := 2 ^ 25 < p)
    omega
  have lowVal : (clk0 + clk1 * 65536).val = clk0.val + clk1.val * 65536 := by
    rw [ZMod.val_add_of_lt lowAddLt, highLimbVal]
  have incrementAddLt : (clk0 + clk1 * 65536).val + delta.val < p := by
    rw [lowVal, clk0Val, hdelta]
    have := Fact.out (p := 2 ^ 25 < p)
    omega
  have incrementedVal : (clk0 + clk1 * 65536 + delta).val =
      (clk0 + clk1 * 65536).val + k := by
    rw [ZMod.val_add_of_lt incrementAddLt, hdelta]
  simp only [clkNat, incrementedVal]
  omega

/-- The two CPUState clock byte bounds, bound to a row view's committed state block. -/
structure ViewClockBounds (view : Trace.RowView (ZMod p)) : Prop where
  clk0 : ((view.state.clk_0_16 - 1) * (8 : ZMod p)⁻¹).val < 2 ^ 13
  clk1 : view.state.clk_16_24.val < 2 ^ 8

/-- A retained `CPUState` reader plus the finished Byte guarantees bound the completed chip's view
clock limbs — the raw-bounds companion of `circuitStateTimeStep_of_cpuStateContract`, feeding the
`+ 2`/`+ 3`/`+ 4` effect-slot decodes that the eight-tick theorem does not expose. -/
theorem viewClockBounds_of_cpuStateContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (contract : CircuitCPUStateTimeContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      Channels.byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput (Environment.fromArray physical data))
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput (Environment.fromArray physical data))).is_real
        = 1) :
    ViewClockBounds (view
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput (Environment.fromArray physical data))
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput (Environment.fromArray physical data))) := by
  unfold CircuitCPUStateTimeContract at contract
  dsimp only at contract
  obtain ⟨cpuOffset, cpuInput, cpuMem, binding⟩ := contract
  set component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation } with hcomponent
  set env := Environment.fromArray physical data with henv
  have rowGuarantees : component.rowOperations.ChannelGuarantees Channels.byteChannel.toRaw env :=
    (Component.channelGuarantees_iff env Channels.byteChannel.toRaw).mp guarantees
  have cpuGuarantees := channelGuarantees_subcircuit_of_mem Channels.byteChannel.toRaw env
    component.rowOperations
    ((Readers.CPUState.circuit (p := p)).toSubcircuit cpuOffset cpuInput) cpuMem rowGuarantees
  have inputEq : Eval.eval env (varFromOffset Input 0) = component.rowInput env :=
    eval_varFromOffset_valueFromOffset Input 0 env
  have outputEq : Eval.eval env (circuit.output (varFromOffset Input 0) (size Input)) =
      component.rowOutput env := by
    simp only [component, Component.rowOutput, circuit_norm]
  have bound := binding env
  rw [inputEq, outputEq] at bound
  have cpuReal : Expression.eval env cpuInput.is_real = 1 := bound.real_eq.trans real
  obtain ⟨clk0Bound, clk1Bound⟩ :=
    Readers.CPUState.bounds_of_byteGuarantees cpuInput cpuOffset env cpuGuarantees cpuReal
  constructor
  · rw [← bound.clk0_eq]
    exact clk0Bound
  · rw [← bound.clk1_eq]
    exact clk1Bound

/-! ### The canonical R-type Memory message shapes -/

omit [Fact (2 ^ 17 < p)] in
/-- `(3 : ZMod p)` decodes as the natural number 3 (the op_b read-back effect slot). -/
lemma val_3_zmod_p : (3 : ZMod p).val = 3 := by
  have : (2 ^ 25 : ℕ) < p := Fact.out
  exact ZMod.val_natCast_of_lt (show (3 : ℕ) < p by omega)

omit [Fact p.Prime] [Fact (2 ^ 25 < p)] in
/-- The read-prior pull message an R-type register slot consumes. -/
@[expose] def rtypePriorMessage (view : Trace.RowView (ZMod p)) (index : ZMod p)
    (access : Circuits.Types.RegisterAccessCols (ZMod p)) : MemoryMsg (ZMod p) :=
  ⟨view.state.clk_high, access.access_timestamp.prev_low, index, 0, 0, access.prev_value⟩

omit [Fact p.Prime] [Fact (2 ^ 25 < p)] in
/-- The read-back push message an R-type register slot produces at effect offset `delta`. -/
@[expose] def rtypeReadBackMessage (view : Trace.RowView (ZMod p)) (index : ZMod p)
    (access : Circuits.Types.RegisterAccessCols (ZMod p)) (delta : ZMod p) : MemoryMsg (ZMod p) :=
  ⟨view.state.clk_high, view.state.clk_0_16 + view.state.clk_16_24 * 65536 + delta,
   index, 0, 0, access.prev_value⟩

omit [Fact p.Prime] [Fact (2 ^ 25 < p)] in
/-- The committed `op_a` register-write push message at the `+ 4` effect slot. -/
@[expose] def rtypeWriteMessage (view : Trace.RowView (ZMod p)) : MemoryMsg (ZMod p) :=
  ⟨view.state.clk_high, view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 4,
   view.adapter.op_a, 0, 0, view.rdWrite⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- A read-prior pull's low clock is the pulled record's timestamp `prev_low` — a `rfl` unfolding of
the message projection, so a decoded-row goal can be rewritten to the symbolic operand spelling before
crossing to the reader `Spec` (avoiding the `.clk_low`-of-message whnf blowup on the decoded view). -/
theorem clk_low_rtypePriorMessage (view : Trace.RowView (ZMod p)) (index : ZMod p)
    (access : Circuits.Types.RegisterAccessCols (ZMod p)) :
    (rtypePriorMessage view index access).clk_low = access.access_timestamp.prev_low := rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- A read-back push's low clock is the window start plus its effect offset — the symbolic spelling. -/
theorem clk_low_rtypeReadBackMessage (view : Trace.RowView (ZMod p)) (index : ZMod p)
    (access : Circuits.Types.RegisterAccessCols (ZMod p)) (delta : ZMod p) :
    (rtypeReadBackMessage view index access delta).clk_low
      = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + delta := rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- The op_a write push's low clock is the window start plus four — the symbolic spelling. -/
theorem clk_low_rtypeWriteMessage (view : Trace.RowView (ZMod p)) :
    (rtypeWriteMessage view).clk_low
      = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 4 := rfl

omit [Fact (2 ^ 17 < p)] in
/-- A read-back push's decoded time is the window start plus its effect offset. -/
theorem timeNat_rtypeReadBackMessage {view : Trace.RowView (ZMod p)}
    (bounds : ViewClockBounds view) (index : ZMod p)
    (access : Circuits.Types.RegisterAccessCols (ZMod p)) {delta : ZMod p} {k : ℕ}
    (hdelta : delta.val = k) (hk : k ≤ 8) :
    MemoryMsg.timeNat (rtypeReadBackMessage view index access delta) =
      StateMsg.timeNat (statePullOfView view) + k :=
  clkNat_add_delta_of_cpuState_bounds _ _ _ _ k hdelta hk bounds.clk0 bounds.clk1

omit [Fact (2 ^ 17 < p)] in
/-- The `op_a` write push's decoded time is the window start plus four. -/
theorem timeNat_rtypeWriteMessage {view : Trace.RowView (ZMod p)}
    (bounds : ViewClockBounds view) :
    MemoryMsg.timeNat (rtypeWriteMessage view) =
      StateMsg.timeNat (statePullOfView view) + 4 :=
  clkNat_add_delta_of_cpuState_bounds _ _ _ _ 4 val_4_zmod_p (by omega) bounds.clk0 bounds.clk1

omit [Fact (2 ^ 17 < p)] in
/-- The view's state push decodes exactly eight ticks after its state pull. -/
theorem timeNat_statePushOfView_eight {view : Trace.RowView (ZMod p)}
    (bounds : ViewClockBounds view) :
    StateMsg.timeNat (statePushOfView view) = StateMsg.timeNat (statePullOfView view) + 8 :=
  clkNat_add_delta_of_cpuState_bounds _ _ _ _ 8 val_8_zmod_p (le_refl 8) bounds.clk0 bounds.clk1

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- A register index below 32 round-trips through its canonical five-bit encoding. -/
theorem registerIndexCast (x : ZMod p) (bound : x.val < 32) :
    ((BitVec.ofNat 5 x.val).toNat : ZMod p) = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.val < 2 ^ 5 by omega)]
  exact ZMod.natCast_zmod_val _

/-! ## Classifying the register slots -/

/-- Before the register write slot, a read-back preserves the pulled value.
A RAM key additionally requires that the row leaves RAM unchanged. -/
theorem ClassifiedPush.readBack {view : Trace.RowView (ZMod p)} {rf : Semantics.RowFacts p}
    {index delta : ZMod p} {access : Circuits.Types.RegisterAccessCols (ZMod p)} {k : ℕ}
    (bounds : ViewClockBounds view) (state : rf.statePull = statePullOfView view)
    (step : delta.val = k) (early : k < 4)
    (prior : (rtypePriorMessage view index access, StateMsg.timeNat rf.statePull) ∈ rf.memPulls)
    (safe : ∀ cell : RamCell,
      MemoryMsg.locOf (rtypeReadBackMessage view index access delta) = MemLoc.ram cell →
      view.commit.memWrite = none) :
    ClassifiedPush view rf (rtypeReadBackMessage view index access delta) := by
  have time := timeNat_rtypeReadBackMessage bounds index access step (by omega)
  rw [← state] at time
  exact Or.inl ⟨_, prior, rfl, rfl, by omega, by omega, safe⟩

/-- A destination write posts its checked word at offset four. -/
theorem ClassifiedPush.write {view : Trace.RowView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view) (state : rf.statePull = statePullOfView view)
    (writes : view.commit.writesReg = true) (register : view.adapter.op_a.val < 32)
    (value : Word.isU64 view.rdWrite) : ClassifiedPush view rf (rtypeWriteMessage view) := by
  have index := registerIndexCast _ register
  refine Or.inr (Or.inl ⟨writes, value, ⟨_, MemoryMsg.locOf_register _ _ index rfl rfl, index⟩,
    rfl, ?_⟩)
  rw [timeNat_rtypeWriteMessage bounds, ← state]

/-- Rows that read A as a source return its prior value at offset four. -/
theorem ClassifiedPush.preserveA {view : Trace.RowView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view) (state : rf.statePull = statePullOfView view)
    (silent : view.commit.writesReg = false) (register : view.adapter.op_a.val < 32)
    (prior : (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull) ∈ rf.memPulls) :
    ClassifiedPush view rf (rtypeReadBackMessage view view.adapter.op_a
      view.adapter.op_a_memory 4) := by
  have index := registerIndexCast _ register
  refine Or.inr (Or.inr (Or.inl ⟨silent, _, prior,
    ⟨_, MemoryMsg.locOf_register _ _ index rfl rfl⟩, rfl, rfl, ?_⟩))
  rw [timeNat_rtypeReadBackMessage bounds _ _ val_4_zmod_p (by omega), ← state]

/-- Jump and upper-immediate destinations select a write or the architectural
zero word. The latter is distinct from reading back a prior source operand. -/
theorem ClassifiedPush.destination {view : Trace.RowView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view) (state : rf.statePull = statePullOfView view)
    (commit : view.commit = Trace.CommitEffect.destination view.adapter.op_a_0)
    (binary : view.adapter.op_a_0 = 0 ∨ view.adapter.op_a_0 = 1)
    (register : view.adapter.op_a.val < 32) (value : Word.isU64 view.rdWrite)
    (zeroIndex : view.adapter.op_a_0 = 1 → view.adapter.op_a = 0)
    (zeroValue : view.adapter.op_a_0 = 1 → Word.toBitVec64 view.rdWrite = 0) :
    ClassifiedPush view rf (rtypeWriteMessage view) := by
  rcases binary with flag | flag
  · refine ClassifiedPush.write bounds state ?_ register value
    rw [commit, Trace.CommitEffect.destination, ite_eq_left flag]
    rfl
  · have index : ((0#5).toNat : ZMod p) = view.adapter.op_a := by simp [zeroIndex flag]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, value, MemoryMsg.locOf_register _ 0#5 index rfl rfl,
      zeroValue flag, ?_⟩)))
    · rw [commit, Trace.CommitEffect.destination, ite_eq_right (by rw [flag]; exact one_ne_zero)]
      rfl
    · rw [timeNat_rtypeWriteMessage bounds, ← state]

end RType

end SP1Clean.Soundness
