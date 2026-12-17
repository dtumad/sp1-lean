module

public import SP1Clean.Soundness.GroundingAdapter
import SP1Clean.Soundness.RefreshElimination
import SP1Clean.Soundness.Grounding.RTypeChips
public import SP1Clean.Soundness.Grounding.ITypeChips
public import SP1Clean.Soundness.Grounding.ALUTypeChips
public import SP1Clean.Soundness.Grounding.JTypeChips
public import SP1Clean.Soundness.Grounding.ControlFlowChips
public import SP1Clean.Machine.Grounding.Memory
import SP1Clean.Soundness.MemoryFrontier
import SP1Clean.Soundness.SystemMemoryRows
import Mathlib.Tactic.IntervalCases

/-! # Chip grounding contracts

`ChipGroundingContracts` bundles wiring, circuit assumptions, routing, readiness and Memory-touch
alignment for each registered instruction chip. Its component-local fields consume physical row
constraints, finished Byte/Program guarantees and authenticated decoding. The resulting step/frame
facts and dynamic grounded rows feed the timed execution argument.

Memory input guarantees come from the actual pull-currency evidence. Register routing is derived
from constraints and Program decoding; it is not an additional assembly premise. State-clock
alignment, execution order and Program authentication belong to the enclosing assembly.

Touch alignment preserves every produced/consumed Memory occurrence while retaining its read
time. Refresh lemmas combine local pushed-record bounds with explicit prior-record bounds; the
assembly derives the latter from balance before eliminating refresh rows. Neither local witness
generation nor a received Memory guarantee supplies this chronology.

Witness-specialized contracts and ledger views over `sp1Ensemble` remain for consumers that have
not moved to the component-local interfaces shared by the native boot and local assemblies (#16).
-/

public section

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Semantics
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Open the current `decoded` row and substitute its chip descriptor — the three-line
`obtain`/`have`/`subst` preamble that every `ChipGroundingContracts` field of every chip anchor
repeats.  `chip`/`physical`/`decoded`/`hchip` are deliberately non-hygienic: the field bodies go on
to use `physical` to build `Environment.fromArray`. -/
scoped macro "chip_subst " desc:term : tactic =>
  `(tactic|
    (obtain ⟨$(Lean.mkIdent `chip), $(Lean.mkIdent `physical)⟩ := $(Lean.mkIdent `decoded)
     have hchip' : $(Lean.mkIdent `chip) = $desc := $(Lean.mkIdent `hchip)
     subst hchip'))

/-- The complete body of a definitional field (`commit_eq`, `imm_b_eq`, …): introduce the row, its
prover data and the descriptor equation, substitute, and close by `rfl`. -/
scoped macro "chip_field_rfl " desc:term : tactic =>
  `(tactic|
    (intro $(Lean.mkIdent `decoded) $(Lean.mkIdent `data) $(Lean.mkIdent `hchip)
     chip_subst $desc
     rfl))

/-- The whole `routing` field of every chip whose `op_a = 0` flag is already discharged by a
`rowViewOpA0_eq_zero_of_constraints` lemma: derive the row constraints, substitute the descriptor,
read the flag off the row view, and feed it to canonical Program decode.  Every binder here is
introduced and consumed inside the expansion, so no name needs to escape hygiene. -/
scoped macro "chip_routing_rowViewOpA0 " flagLemma:ident ", " desc:term : tactic =>
  `(tactic|
    (intro proverData decoded hchip rowConstraints real program decode
     obtain ⟨chip, physical⟩ := decoded
     have hchip' : chip = $desc := hchip
     subst hchip'
     exact decode.op_a_ne_zero_of_op_a_0_eq_zero
       ($flagLemma (Environment.fromArray physical proverData) rowConstraints)))

/-- The `op_b`/`op_c` `isU64` preamble shared by the six RAM anchors whose `assumptions` field reads
its row through `circuitRowViewOf`: name the row environment, extract the decoded immediate, and
restate the pulled base word and the immediate against the circuit's own row view.  `env`,
`immediate`, `base` and `immediate'` are all consumed by the caller afterwards, so they are
introduced non-hygienically. -/
scoped macro "chip_base_immediate " viewDecoded:ident ", " circ:ident ", " rowView:ident : tactic => do
  let generation := Lean.mkIdent (circ.getId.getPrefix ++ `generation)
  `(tactic|
    (let $(Lean.mkIdent `env) :=
       Environment.fromArray $(Lean.mkIdent `physical) $(Lean.mkIdent `proverData)
     have $(Lean.mkIdent `immediate) := $(Lean.mkIdent `decode).immediate_words_isU64.2 (by
       simp only [programAccess, ProgramAccess.toRow, $viewDecoded:ident,
         circuitRowViewOf_eq_typed, $rowView:ident, Circuits.Types.ITypeReader.toAdapterView])
     have $(Lean.mkIdent `base) : Word.isU64
         ((circuitRowViewOf $circ $generation $rowView
           $(Lean.mkIdent `env)).adapter.op_b_memory.prev_value) := by
       simpa only [$viewDecoded:ident, $(Lean.mkIdent `env):ident] using
         $(Lean.mkIdent `pulled).2.2
     have $(Lean.mkIdent `immediate') : Word.isU64
         (circuitRowViewOf $circ $generation $rowView $(Lean.mkIdent `env)).adapter.op_c := by
       simpa only [programAccess, ProgramAccess.toRow, $viewDecoded:ident,
         $(Lean.mkIdent `env):ident] using $(Lean.mkIdent `immediate)))

/-- The `rd == x0` routing conclusion for one decoded row, phrased against the descriptor's declared
`RdGuard`.  A chip contract proves it from the chip's own routing constraint and canonical Program
decode; `readiness` may then consume it (notably `.nonX0` chips' `op_a ≠ 0` invariant). -/
@[expose] def RdGuardFact (chip : SupportedChip p) (view : Trace.RowView (ZMod p)) : Prop :=
  match chip.rdGuard with
  | .any => True
  | .nonX0 => view.adapter.op_a ≠ 0
  | .onlyX0 => view.adapter.op_a = 0

/-- Every push of a wired row lands inside the row's effect window `[t, t+4]` — the generic
`TouchOK.push_lo`/`push_hi` half of the touch discipline, already forced by
`RowWiring.push_classified` for every chip. -/
theorem RowWiring.push_window {view : Trace.RowView (ZMod p)} {rf : Semantics.RowFacts p}
    (wiring : RowWiring view rf) :
    ∀ m ∈ rf.memPushes, StateMsg.timeNat rf.statePull ≤ MemoryMsg.timeNat m ∧
      MemoryMsg.timeNat m ≤ StateMsg.timeNat rf.statePull + 4 := by
  intro m hm
  rcases wiring.push_classified m hm with ⟨mp, -, -, -, hlo, hhi, -⟩ | ⟨-, -, -, -, ht⟩ |
    ⟨-, mp, -, -, -, -, ht⟩ | ⟨-, -, -, -, ht⟩ | ⟨-, -, -, ht, -⟩
  · exact ⟨hlo, by omega⟩
  · omega
  · omega
  · omega
  · omega

section Contracts

variable [Fact (2 ^ 25 < p)]

/-- Legacy ensemble specialization of the readiness boundary. New assemblies use
`ChipReadinessLocalContract`, and existing witness-facing consumers retain this proposition. -/
@[expose] def ChipReadinessContract (chip : SupportedChip p) : Prop :=
  ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints → witness.BalancedChannels →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      RdGuardFact chip (decoded.toChipRow witness.data).view →
      ∀ (program : GuestProgram),
      decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
      DecodedRowOpenSoundnessInputs decoded witness.data →
      ∀ (state : SailState),
      Soundness.ValueOperandsBound (decoded.toChipRow witness.data).view state →
      Soundness.SourceAValueBound (decoded.toChipRow witness.data).view state →
      MemoryPullsBound (decoded.ordinaryRowFacts witness.data) state →
        (decoded.toChipRow witness.data).kind.advanceReady
          (decoded.toChipRow witness.data).inputs (decoded.toChipRow witness.data).cols
          program state

/-- Legacy ensemble specialization of the circuit-assumption boundary. New assemblies use
`ChipAssumptionsLocalContract`. -/
@[expose] def ChipAssumptionsContract (chip : SupportedChip p) : Prop :=
  ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints → witness.BalancedChannels →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
      decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
      decoded.chip.table.operations.ChannelGuarantees Channels.memoryChannel.toRaw
        (decoded.environment witness.data) →
      decoded.chip.table.CircuitAssumptions (decoded.environment witness.data)

/-- The state-dependent readiness boundary shared by every chip-family constructor.  It is asked
only after the row's open circuit inputs and all three live register-source bindings have been
derived from the exact grounded Memory interactions. -/
@[expose] def ChipReadinessLocalContract (chip : SupportedChip p) : Prop :=
  ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip → DecodedRowStaticInputs decoded proverData →
      (decoded.toChipRow proverData).is_real = 1 →
      RdGuardFact chip (decoded.toChipRow proverData).view →
      ∀ (program : GuestProgram),
      decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
      DecodedRowOpenSoundnessInputs decoded proverData →
      ∀ (state : SailState),
      Soundness.ValueOperandsBound (decoded.toChipRow proverData).view state →
      Soundness.SourceAValueBound (decoded.toChipRow proverData).view state →
      MemoryPullsBound (decoded.ordinaryRowFacts proverData) state →
        (decoded.toChipRow proverData).kind.advanceReady
          (decoded.toChipRow proverData).inputs (decoded.toChipRow proverData).cols
          program state

/-- The dynamic circuit-input contract shared by every chip-family constructor.  Naming this
dependent proposition keeps the selected chip descriptor folded while individual bundle instances
are elaborated; unfolding a full `GeneralFormalCircuit` merely to discover its `Assumptions`
projection is both semantically irrelevant and prohibitively expensive. -/
@[expose] def ChipAssumptionsLocalContract (chip : SupportedChip p) : Prop :=
  ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip → DecodedRowStaticInputs decoded proverData →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
      decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
      decoded.chip.table.operations.ChannelGuarantees Channels.memoryChannel.toRaw
        (decoded.environment proverData) →
      decoded.chip.table.CircuitAssumptions (decoded.environment proverData)

/-- **The per-chip grounding-contract bundle.**  Everything the dynamic capstone seam needs from
one registered chip, quantified over the physical row evidence supplied by any assembly:
constraints, finished Byte/Program channels, registry membership, the active selector, and
currency-derived open circuit inputs.  See the module doc for the field rationale and the
deliberately absent assembly-level facts. -/
structure ChipGroundingContracts (chip : SupportedChip p) : Prop where
  /-- The chip has migrated to the uniform `ChipKind.advance` payload. -/
  migrated : chip.kind.advance.isSome = true
  /-- The per-row `RowWiring` producer: the message ↔ view correspondences the grounding adapter
  consumes, from the finished Byte channel (clock decode), independently grounded Program decode
  (register-index bounds), and the row's own push `Requirements`. -/
  wiringLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip → DecodedRowStaticInputs decoded proverData →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
      decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
      DecodedRowOpenSoundnessInputs decoded proverData →
      RowWiring (decoded.toChipRow proverData).view (decoded.ordinaryRowFacts proverData)

  /-- The chip circuit's soundness-side `Assumptions` follow once the row's actual Memory pulls
  satisfy the Memory-channel guarantee.  This dependency is intentional: operand range facts belong
  to grounded Memory currency, while decode/address facts may additionally use constraints and the
  finished Byte/Program channels.  Requiring the whole assumption bundle before Memory grounding
  would reverse that dependency for load/store/shift chips. -/
  assumptionsLocal : ChipAssumptionsLocalContract chip
  /-- The descriptor's `rd` guard follows from its physical assertion system and the canonical
  committed Program decode.  In particular, this field must not appeal to trace-generator routing
  or infer row existence from an unrelated selector. -/
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  /-- The `advanceReady` producer: the reader passthrough (`cols = main inp`), committed Program
  decode facts (for example an immediate selector or decoded-PC bound), and whatever the routing
  guard supplies (`op_a ≠ 0` for the `.nonX0` write-routing chips). Readiness is relative to the
  canonical ROM decode and the live state supplied by incoming Memory currency. -/
  readinessLocal : ChipReadinessLocalContract chip
  /-- The component-local aligned-carrier `RowOK` producer (arc B): the row's memory touches admit an aligned
  ordering (`AlignsWith`) whose `TouchOK`/per-key `IsChain`/push-`ClkBound`/conditional-slot facts
  feed `rowOK_alignedOf`.  Register-index bounds come from Program decoding; timestamp bounds come
  from the finished Byte guarantees.  This field deliberately has no
  `DecodedRowOpenSoundnessInputs`: `RowOK` is an input to the grounding walk, so it cannot depend on
  the Memory truth that the walk itself produces.

  The slot conjunct is **doubly conditional**: it assumes both timestamp facts of the *pulled*
  record — the low-limb bus guarantee `MemoryMsg.ClkBound` and the genuine 24-bit high limb.  That
  keeps the physical range fact out of this field's premises, which is what breaks the dependency
  cycle: the per-row touch lists must exist before the capstone's per-location memory balance can
  derive either fact, and the capstone discharges both antecedents from that balance. -/
  rowAlignedLocal : ∀ (proverData : ProverData (ZMod p))
    (decoded : DecodedInstructionRow p), decoded.chip = chip →
      (decoded.toChipRow proverData).is_real = 1 →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw (decoded.environment proverData) →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
        ∃ touches : List (Touch p),
          PreservesAddresses touches ∧ AlignsWith (alignedOf (decoded.ordinaryRowFacts proverData) touches)
              (decoded.ordinaryRowFacts proverData) ∧
            (∀ tc ∈ touches,
              TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts proverData).statePull)
                tc.1 tc.2) ∧
            (∀ loc : MemLoc, List.IsChain
              (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
              (touches.filter (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
            (∀ tc ∈ touches, SP1Clean.Channels.MemoryMsg.ClkBound tc.2) ∧
            (∀ tc ∈ touches, SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
              (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
                MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ChipGroundingContracts.wiring {chip : SupportedChip p}
    (contracts : ChipGroundingContracts chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints → witness.BalancedChannels →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
      decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
      DecodedRowOpenSoundnessInputs decoded witness.data →
      RowWiring (decoded.toChipRow witness.data).view (decoded.ordinaryRowFacts witness.data) := by
  intro witness constraints balanced decoded hchip member
  exact contracts.wiringLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ChipGroundingContracts.assumptions {chip : SupportedChip p}
    (contracts : ChipGroundingContracts chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ChipGroundingContracts.routing {chip : SupportedChip p}
    (contracts : ChipGroundingContracts chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ChipGroundingContracts.readiness {chip : SupportedChip p}
    (contracts : ChipGroundingContracts chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- The legacy assembly supplies the physical constraints and Byte guarantees to the local
alignment contract. The public assembly-level statement is preserved. -/
theorem ChipGroundingContracts.rowAligned {chip : SupportedChip p}
    (contracts : ChipGroundingContracts chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints → witness.BalancedChannels →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
        ∃ touches : List (Touch p),
          PreservesAddresses touches ∧ AlignsWith (alignedOf (decoded.ordinaryRowFacts witness.data) touches)
              (decoded.ordinaryRowFacts witness.data) ∧
            (∀ tc ∈ touches,
              TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts witness.data).statePull)
                tc.1 tc.2) ∧
            (∀ loc : MemLoc, List.IsChain
              (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
              (touches.filter (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
            (∀ tc ∈ touches, SP1Clean.Channels.MemoryMsg.ClkBound tc.2) ∧
            (∀ tc ∈ touches, SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
              (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
                MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  intro witness constraints balanced decoded same member real program decode
  exact contracts.rowAlignedLocal witness.data decoded same real
    (decodedInstructionRow_constraints witness constraints decoded member)
    (decodedInstructionRow_byteGuarantees witness constraints balanced decoded member) program decode

end Contracts

/-! ## Arc-B memory-balance reconciliation (walk input ⑦)

The walk's per-location Memory balance is stated over the *aligned* carrier of the *ordered* real
rows; a ledger balance may instead be stated over the *ordinary* carrier in physical row order.
These lemmas bridge the two: `pushesAt`/`pullsAt` are invariant under (a) a permutation of the row batch
(the exhaustive `Perm`) and (b) the per-row `AlignsWith` push/pull permutations. -/

omit [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)] in
/-- Per-row: an aligned carrier and its ordinary row contribute the *same* per-location push multiset
(the aligned pushes are a `Perm` of the ordinary ones). -/
theorem rowPushesAt_coe_eq_of_alignsWith {r_align r_ord : RowFacts p}
    (h : AlignsWith r_align r_ord) (loc : MemLoc) :
    (↑(rowPushesAt r_align loc) : Multiset (Channels.MemoryMsg (ZMod p))) =
      ↑(rowPushesAt r_ord loc) :=
  Multiset.coe_eq_coe.mpr (h.pushes.filter fun m => Semantics.MemoryMsg.locOf m = loc)

omit [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)] in
/-- Per-row pull twin of `rowPushesAt_coe_eq_of_alignsWith` (the aligned pull *messages* are a `Perm`
of the ordinary ones). -/
theorem rowPullsAt_coe_eq_of_alignsWith {r_align r_ord : RowFacts p}
    (h : AlignsWith r_align r_ord) (loc : MemLoc) :
    (↑(rowPullsAt r_align loc) : Multiset (Channels.MemoryMsg (ZMod p))) =
      ↑(rowPullsAt r_ord loc) :=
  Multiset.coe_eq_coe.mpr (h.pulls.filter fun m => Semantics.MemoryMsg.locOf m = loc)

omit [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)] in
/-- `pushesAt`/`pullsAt` are permutation-invariant in the row batch (a `List.sum` of per-row
multisets). -/
theorem pushesAt_perm {rows rows' : List (RowFacts p)} (h : rows.Perm rows') (loc : MemLoc) :
    pushesAt rows loc = pushesAt rows' loc :=
  (h.map _).sum_eq

omit [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)] in
theorem pullsAt_perm {rows rows' : List (RowFacts p)} (h : rows.Perm rows') (loc : MemLoc) :
    pullsAt rows loc = pullsAt rows' loc :=
  (h.map _).sum_eq

/-! ## R-type family constructor -/

section RTypeContracts

variable [Fact (2 ^ 25 < p)]

/-- The genuinely chip-specific residue for a canonical register-register six-pack.  The constructor
below owns all shared Memory extraction, range, decode-bound, wiring, and aligned-carrier reasoning. -/
structure RTypeChipGroundingData (chip : SupportedChip p) : Prop where
  migrated : chip.kind.advance.isSome = true
  memoryShape : RTypeMemoryInteractionShape chip
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      RTypeTimestampBounds (decoded.toChipRow data).view
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite
  imm_b_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0
  imm_c_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_c = 0
  assumptionsLocal : ChipAssumptionsLocalContract chip
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem RTypeChipGroundingData.assumptions {chip : SupportedChip p}
    (contracts : RTypeChipGroundingData chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem RTypeChipGroundingData.routing {chip : SupportedChip p}
    (contracts : RTypeChipGroundingData chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view
 := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem RTypeChipGroundingData.readiness {chip : SupportedChip p}
    (contracts : RTypeChipGroundingData chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Turn one R-type residue bundle into the full grounding contract. -/
theorem RTypeChipGroundingData.toContracts {chip : SupportedChip p}
    (data : RTypeChipGroundingData chip) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have requirements := staticInputs.fullRequirements openInputs
    have consumed_eq := consumedMemoryMessages_eq_of_rtypeShape data.memoryShape decoded
      proverData hchip real
    have produced_eq := producedMemoryMessages_eq_of_rtypeShape data.memoryShape decoded
      proverData hchip real
    have writeU64 : Word.isU64 (decoded.toChipRow proverData).view.rdWrite := by
      have hmem : rtypeWriteMessage (decoded.toChipRow proverData).view ∈
          decoded.producedMemoryMessages proverData := by
        rw [produced_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact producedMemoryMessages_isU64_of_fullRequirements decoded proverData requirements _ hmem
    have registerBounds := decode.register_bounds
    have operandBounds :
        (decoded.toChipRow proverData).view.adapter.op_a.val < 32 ∧
          ((decoded.toChipRow proverData).view.adapter.op_b[0]).val < 32 ∧
          ((decoded.toChipRow proverData).view.adapter.op_c[0]).val < 32 :=
      ⟨registerBounds.1,
        registerBounds.2.1 (data.imm_b_eq decoded proverData hchip),
        registerBounds.2.2 (data.imm_c_eq decoded proverData hchip)⟩
    exact rowWiring_rtype_of_decoded decoded proverData bounds
      (data.commit_eq decoded proverData hchip) operandBounds.1 writeU64 consumed_eq produced_eq
  assumptionsLocal := data.assumptionsLocal
  routingLocal := data.routingLocal
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨rtypeTouches (decoded.toChipRow proverData).view
      (decoded.ordinaryRowFacts proverData), .cons rfl (.cons rfl (.cons rfl .nil)), ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps := data.timestampBounds decoded proverData hchip byteG real
    have registerBounds := decode.register_bounds
    have opa_lt := registerBounds.1
    have opb_lt := registerBounds.2.1 (data.imm_b_eq decoded proverData hchip)
    have opc_lt := registerBounds.2.2 (data.imm_c_eq decoded proverData hchip)
    exact rowAligned_rtype_of_shape data.memoryShape decoded proverData hchip real bounds timestamps
      opa_lt opb_lt opc_lt

end RTypeContracts

/-! ## I-type family constructor -/

section ITypeContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for a canonical register-plus-immediate four-pack. -/
structure ITypeChipGroundingData (chip : SupportedChip p) : Prop where
  migrated : chip.kind.advance.isSome = true
  memoryShape : ITypeMemoryInteractionShape chip
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ITypeTimestampBounds (decoded.toChipRow data).view
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite
  imm_b_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0
  assumptionsLocal : ChipAssumptionsLocalContract chip
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ITypeChipGroundingData.assumptions {chip : SupportedChip p}
    (contracts : ITypeChipGroundingData chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ITypeChipGroundingData.routing {chip : SupportedChip p}
    (contracts : ITypeChipGroundingData chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ITypeChipGroundingData.readiness {chip : SupportedChip p}
    (contracts : ITypeChipGroundingData chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Turn one I-type residue bundle into the full grounding contract. -/
theorem ITypeChipGroundingData.toContracts {chip : SupportedChip p}
    (data : ITypeChipGroundingData chip) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have requirements := staticInputs.fullRequirements openInputs
    have consumedEq := consumedMemoryMessages_eq_of_itypeShape data.memoryShape decoded
      proverData hchip real
    have producedEq := producedMemoryMessages_eq_of_itypeShape data.memoryShape decoded
      proverData hchip real
    have writeU64 : Word.isU64 (decoded.toChipRow proverData).view.rdWrite := by
      have writeMem : rtypeWriteMessage (decoded.toChipRow proverData).view ∈
          decoded.producedMemoryMessages proverData := by
        rw [producedEq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact producedMemoryMessages_isU64_of_fullRequirements decoded proverData requirements _
        writeMem
    have registerBounds := decode.register_bounds
    exact rowWiring_itype_of_decoded decoded proverData bounds
      (data.commit_eq decoded proverData hchip)
      (data.memoryShape.imm_c_eq_one decoded proverData hchip) registerBounds.1 writeU64
      consumedEq producedEq
  assumptionsLocal := data.assumptionsLocal
  routingLocal := data.routingLocal
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨itypeTouches (decoded.toChipRow proverData).view
      (decoded.ordinaryRowFacts proverData), .cons rfl (.cons rfl .nil), ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps := data.timestampBounds decoded proverData hchip byteG real
    have registerBounds := decode.register_bounds
    have opbLt := registerBounds.2.1 (data.imm_b_eq decoded proverData hchip)
    exact rowAligned_itype_of_shape data.memoryShape decoded proverData hchip real bounds
      timestamps registerBounds.1 opbLt

end ITypeContracts

/-! ## Immediate-capable ALU family constructor -/

section ALUTypeContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for the conditional six-pack shared by Addw, Bitwise, Lt, and the two
shift chips.  Decode chooses the register/immediate form; the constructor owns both physical Memory
layouts and all timed wiring. -/
structure ALUTypeChipGroundingData (chip : SupportedChip p) : Prop where
  migrated : chip.kind.advance.isSome = true
  memoryShape : ConstrainedALUTypeMemoryInteractionShape chip
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ALUTypeTimestampBounds (decoded.toChipRow data).view
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite
  imm_b_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0
  assumptionsLocal : ChipAssumptionsLocalContract chip
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ALUTypeChipGroundingData.assumptions {chip : SupportedChip p}
    (contracts : ALUTypeChipGroundingData chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ALUTypeChipGroundingData.routing {chip : SupportedChip p}
    (contracts : ALUTypeChipGroundingData chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ALUTypeChipGroundingData.readiness {chip : SupportedChip p}
    (contracts : ALUTypeChipGroundingData chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Turn one immediate-capable ALU residue bundle into the complete grounding contract. -/
theorem ALUTypeChipGroundingData.toContracts {chip : SupportedChip p}
    (data : ALUTypeChipGroundingData chip) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have rowConstraints := staticInputs.constraints
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have requirements := staticInputs.fullRequirements openInputs
    have immBinary : (decoded.toChipRow proverData).view.adapter.imm_c = 0 ∨
        (decoded.toChipRow proverData).view.adapter.imm_c = 1 := by
      simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2
    have writeMem : rtypeWriteMessage (decoded.toChipRow proverData).view ∈
        decoded.producedMemoryMessages proverData := by
      rcases immBinary with register | immediate
      · rw [producedMemoryMessages_eq_of_aluType_register data.memoryShape decoded proverData
          hchip rowConstraints real register]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [producedMemoryMessages_eq_of_aluType_immediate data.memoryShape decoded proverData
          hchip rowConstraints real immediate]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    have writeU64 : Word.isU64 (decoded.toChipRow proverData).view.rdWrite :=
      producedMemoryMessages_isU64_of_fullRequirements decoded proverData requirements _ writeMem
    exact rowWiring_aluType_of_shape data.memoryShape decoded proverData hchip rowConstraints
      real bounds
      (data.commit_eq decoded proverData hchip)
      (by simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2)
      decode.register_bounds.1 writeU64
  assumptionsLocal := data.assumptionsLocal
  routingLocal := data.routingLocal
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps := data.timestampBounds decoded proverData hchip rowConstraints byteG real
    have registerBounds := decode.register_bounds
    have immBinary : (decoded.toChipRow proverData).view.adapter.imm_c = 0 ∨
        (decoded.toChipRow proverData).view.adapter.imm_c = 1 := by
      simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2
    exact rowAligned_aluType_of_shape data.memoryShape decoded proverData hchip rowConstraints
      real bounds timestamps immBinary registerBounds.1
      (registerBounds.2.1 (data.imm_b_eq decoded proverData hchip)) registerBounds.2.2

end ALUTypeContracts

/-! ## Immutable immediate-capable ALU constructor -/

section ImmutableALUTypeContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for an immediate-capable ALU row that discards its result. The register
form reads back A/B/C; the immediate form reads back only A/B. -/
structure ImmutableALUTypeChipGroundingData (chip : SupportedChip p) : Prop where
  migrated : chip.kind.advance.isSome = true
  memoryShape : ImmutableALUTypeMemoryInteractionShape chip
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ALUTypeTimestampBounds (decoded.toChipRow data).view
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.noWrite
  assumptionsLocal : ChipAssumptionsLocalContract chip
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableALUTypeChipGroundingData.assumptions {chip : SupportedChip p}
    (contracts : ImmutableALUTypeChipGroundingData chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableALUTypeChipGroundingData.routing {chip : SupportedChip p}
    (contracts : ImmutableALUTypeChipGroundingData chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableALUTypeChipGroundingData.readiness {chip : SupportedChip p}
    (contracts : ImmutableALUTypeChipGroundingData chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Turn an immutable ALU residue bundle into the complete per-chip grounding contract. -/
theorem ImmutableALUTypeChipGroundingData.toContracts {chip : SupportedChip p}
    (data : ImmutableALUTypeChipGroundingData chip) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode _openInputs
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have immBinary : (decoded.toChipRow proverData).view.adapter.imm_c = 0 ∨
        (decoded.toChipRow proverData).view.adapter.imm_c = 1 := by
      simpa only [programAccess, ProgramAccess.toRow] using
        decode.immediate_flags_binary.2
    rcases immBinary with register | immediate
    · have consumed := consumedMemoryMessages_eq_of_immutableAlu_register
        data.memoryShape decoded proverData hchip real register
      have produced := producedMemoryMessages_eq_of_immutableAlu_register
        data.memoryShape decoded proverData hchip real register
      refine rowWiring_immutableRtype bounds
        (data.commit_eq decoded proverData hchip) decode.register_bounds.1 rfl rfl ?_ ?_
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
        rfl
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
        exact produced
    · have consumed := consumedMemoryMessages_eq_of_immutableAlu_immediate
        data.memoryShape decoded proverData hchip real immediate
      have produced := producedMemoryMessages_eq_of_immutableAlu_immediate
        data.memoryShape decoded proverData hchip real immediate
      refine rowWiring_immutableItype bounds
        (data.commit_eq decoded proverData hchip) immediate decode.register_bounds.1
        rfl rfl ?_ ?_
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
        rfl
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
        exact produced
  assumptionsLocal := data.assumptionsLocal
  routingLocal := data.routingLocal
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps := data.timestampBounds decoded proverData hchip byteG real
    have registerBounds := decode.register_bounds
    have immBinary : (decoded.toChipRow proverData).view.adapter.imm_c = 0 ∨
        (decoded.toChipRow proverData).view.adapter.imm_c = 1 := by
      simpa only [programAccess, ProgramAccess.toRow] using
        decode.immediate_flags_binary.2
    rcases immBinary with register | immediate
    · refine ⟨immutableRtypeTouches (decoded.toChipRow proverData).view
        (decoded.ordinaryRowFacts proverData), .cons rfl (.cons rfl (.cons rfl .nil)), ?_⟩
      have consumed := consumedMemoryMessages_eq_of_immutableAlu_register
        data.memoryShape decoded proverData hchip real register
      have produced := producedMemoryMessages_eq_of_immutableAlu_register
        data.memoryShape decoded proverData hchip real register
      obtain ⟨timestampA, timestampB, timestampCOf⟩ := timestamps
      have timestampC := timestampCOf register
      have slots : ∀ tc ∈ immutableRtypeTouches
          (decoded.toChipRow proverData).view
          (decoded.ordinaryRowFacts proverData),
          SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
            (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
              MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
        intro tc htc hclk _
        simp only [immutableRtypeTouches, List.mem_cons, List.not_mem_nil,
          or_false] at htc
        rcases htc with rfl | rfl | rfl
        · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
            _ _ _ _ _ hclk timestampC rfl rfl rfl
        · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
            _ _ _ _ _ hclk timestampB rfl rfl rfl
        · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
            _ _ _ _ _ hclk timestampA rfl rfl rfl
      refine rowAligned_immutableRtype bounds real registerBounds.1
        (registerBounds.2.1
          (by simpa only [programAccess, ProgramAccess.toRow] using
            data.memoryShape.imm_b_eq_zero decoded proverData hchip))
        (registerBounds.2.2 register) rfl ?_ ?_ slots
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
        rfl
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
        exact produced
    · refine ⟨immutableItypeTouches (decoded.toChipRow proverData).view
        (decoded.ordinaryRowFacts proverData), .cons rfl (.cons rfl .nil), ?_⟩
      have consumed := consumedMemoryMessages_eq_of_immutableAlu_immediate
        data.memoryShape decoded proverData hchip real immediate
      have produced := producedMemoryMessages_eq_of_immutableAlu_immediate
        data.memoryShape decoded proverData hchip real immediate
      obtain ⟨timestampA, timestampB, -⟩ := timestamps
      have slots : ∀ tc ∈ immutableItypeTouches
          (decoded.toChipRow proverData).view
          (decoded.ordinaryRowFacts proverData),
          SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
            (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
              MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
        intro tc htc hclk _
        simp only [immutableItypeTouches, List.mem_cons, List.not_mem_nil,
          or_false] at htc
        rcases htc with rfl | rfl
        · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
            _ _ _ _ _ hclk timestampB rfl rfl rfl
        · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
            _ _ _ _ _ hclk timestampA rfl rfl rfl
      refine rowAligned_immutableItype bounds real registerBounds.1
        (registerBounds.2.1
          (by simpa only [programAccess, ProgramAccess.toRow] using
            data.memoryShape.imm_b_eq_zero decoded proverData hchip))
        rfl ?_ ?_ slots
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
        rfl
      · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
        exact produced

end ImmutableALUTypeContracts

/-! ## Destination-only J-type family constructor -/

section JTypeContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for the destination-only J-type pair shared by JAL and U-type.  Unlike
the nonzero-destination ALU families, these chips genuinely admit `rd = x0`: the circuit still emits
the factored destination push, while the retained `JTypeReader` zeroing gates force its value to
zero. `specFacts` exposes exactly those two reader facts from the folded whole-chip `Spec` on an
active row, where the Program interaction makes the reader's destination selector trusted. -/
structure JTypeChipGroundingData (chip : SupportedChip p) : Prop where
  migrated : chip.kind.advance.isSome = true
  memoryShape : JTypeMemoryInteractionShape chip
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBound : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      JTypeTimestampBound (decoded.toChipRow data).view
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit =
        Trace.CommitEffect.destination (decoded.toChipRow data).view.adapter.op_a_0
  specFacts : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    (decoded.toChipRow data).view.is_real = 1 →
    (decoded.toChipRow data).chipSpec data →
      ((decoded.toChipRow data).view.adapter.op_a_0 = 0 ∨
        (decoded.toChipRow data).view.adapter.op_a_0 = 1) ∧
      ((decoded.toChipRow data).view.adapter.op_a_0 = 1 →
        Word.toBitVec64 (decoded.toChipRow data).view.rdWrite = 0)
  assumptionsLocal : ChipAssumptionsLocalContract chip
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem JTypeChipGroundingData.assumptions {chip : SupportedChip p}
    (contracts : JTypeChipGroundingData chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem JTypeChipGroundingData.routing {chip : SupportedChip p}
    (contracts : JTypeChipGroundingData chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem JTypeChipGroundingData.readiness {chip : SupportedChip p}
    (contracts : JTypeChipGroundingData chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Turn one destination-only J-type residue bundle into the complete grounding contract. -/
theorem JTypeChipGroundingData.toContracts {chip : SupportedChip p}
    (data : JTypeChipGroundingData chip) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have spec := staticInputs.chipSpec
      openInputs
    have specFacts := data.specFacts decoded proverData hchip real spec
    have requirements := staticInputs.fullRequirements openInputs
    have producedEq := producedMemoryMessages_eq_of_jtypeShape data.memoryShape decoded
      proverData hchip real
    have writeMem : rtypeWriteMessage (decoded.toChipRow proverData).view ∈
        decoded.producedMemoryMessages proverData := by
      rw [producedEq]
      exact List.mem_cons_self
    have writeU64 : Word.isU64 (decoded.toChipRow proverData).view.rdWrite :=
      producedMemoryMessages_isU64_of_fullRequirements decoded proverData requirements _ writeMem
    have zeroIndex : (decoded.toChipRow proverData).view.adapter.op_a_0 = 1 →
        (decoded.toChipRow proverData).view.adapter.op_a = 0 := by
      intro flag
      apply decode.op_a_eq_zero_of_op_a_0_eq_one
      simpa only [programAccess, ProgramAccess.toRow] using flag
    exact rowWiring_jtype_of_shape data.memoryShape decoded proverData hchip real bounds
      (data.commit_eq decoded proverData hchip) specFacts.1 decode.register_bounds.1 writeU64
      zeroIndex specFacts.2
  assumptionsLocal := data.assumptionsLocal
  routingLocal := data.routingLocal
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨jtypeTouches (decoded.toChipRow proverData).view
      (decoded.ordinaryRowFacts proverData), .cons rfl .nil, ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamp := data.timestampBound decoded proverData hchip byteG real
    exact rowAligned_jtype_of_shape data.memoryShape decoded proverData hchip real bounds timestamp
      decode.register_bounds.1

end JTypeContracts

/-! ## Conditional-destination I-type constructor -/

section ConditionalITypeContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for an I-type row whose destination may be x0.  JALR is the upstream
instance: its physical four-message layout is the ordinary I-type layout, while its architectural
commit is selected by `op_a_0`. -/
structure ConditionalITypeChipGroundingData (chip : SupportedChip p) : Prop where
  migrated : chip.kind.advance.isSome = true
  memoryShape : ITypeMemoryInteractionShape chip
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ITypeTimestampBounds (decoded.toChipRow data).view
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit =
        Trace.CommitEffect.destination (decoded.toChipRow data).view.adapter.op_a_0
  imm_b_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0
  specFacts : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    (decoded.toChipRow data).view.is_real = 1 →
    (decoded.toChipRow data).chipSpec data →
      ((decoded.toChipRow data).view.adapter.op_a_0 = 0 ∨
        (decoded.toChipRow data).view.adapter.op_a_0 = 1) ∧
      ((decoded.toChipRow data).view.adapter.op_a_0 = 1 →
        Word.toBitVec64 (decoded.toChipRow data).view.rdWrite = 0)
  assumptionsLocal : ChipAssumptionsLocalContract chip
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ConditionalITypeChipGroundingData.assumptions {chip : SupportedChip p}
    (contracts : ConditionalITypeChipGroundingData chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ConditionalITypeChipGroundingData.routing {chip : SupportedChip p}
    (contracts : ConditionalITypeChipGroundingData chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ConditionalITypeChipGroundingData.readiness {chip : SupportedChip p}
    (contracts : ConditionalITypeChipGroundingData chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Assemble the complete grounding contract for a conditional-destination I-type chip. -/
theorem ConditionalITypeChipGroundingData.toContracts {chip : SupportedChip p}
    (data : ConditionalITypeChipGroundingData chip) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have spec := staticInputs.chipSpec
      openInputs
    have facts := data.specFacts decoded proverData hchip real spec
    have requirements := staticInputs.fullRequirements openInputs
    have producedEq := producedMemoryMessages_eq_of_itypeShape data.memoryShape decoded
      proverData hchip real
    have writeMem : rtypeWriteMessage (decoded.toChipRow proverData).view ∈
        decoded.producedMemoryMessages proverData := by
      rw [producedEq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have writeU64 : Word.isU64 (decoded.toChipRow proverData).view.rdWrite :=
      producedMemoryMessages_isU64_of_fullRequirements decoded proverData requirements _ writeMem
    have zeroIndex : (decoded.toChipRow proverData).view.adapter.op_a_0 = 1 →
        (decoded.toChipRow proverData).view.adapter.op_a = 0 := by
      intro flag
      apply decode.op_a_eq_zero_of_op_a_0_eq_one
      simpa only [programAccess, ProgramAccess.toRow] using flag
    exact rowWiring_itypeDestination_of_shape data.memoryShape decoded proverData hchip real
      bounds (data.commit_eq decoded proverData hchip) facts.1 decode.register_bounds.1
      writeU64 zeroIndex facts.2
  assumptionsLocal := data.assumptionsLocal
  routingLocal := data.routingLocal
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨itypeTouches (decoded.toChipRow proverData).view
      (decoded.ordinaryRowFacts proverData), .cons rfl (.cons rfl .nil), ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps := data.timestampBounds decoded proverData hchip byteG real
    exact rowAligned_itype_of_shape data.memoryShape decoded proverData hchip real bounds
      timestamps decode.register_bounds.1
      (decode.register_bounds.2.1
        (by simpa only [programAccess, ProgramAccess.toRow] using
          data.imm_b_eq decoded proverData hchip))

end ConditionalITypeContracts

/-! ## Immutable I-type constructor -/

section ImmutableITypeContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for a two-source, no-register-write I-type row. -/
structure ImmutableITypeChipGroundingData (chip : SupportedChip p) : Prop where
  migrated : chip.kind.advance.isSome = true
  memoryShape : ImmutableITypeMemoryInteractionShape chip
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ImmutableITypeTimestampBounds (decoded.toChipRow data).view
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.noWrite
  assumptionsLocal : ChipAssumptionsLocalContract chip
  routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact chip (decoded.toChipRow proverData).view

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableITypeChipGroundingData.assumptions {chip : SupportedChip p}
    (contracts : ImmutableITypeChipGroundingData chip) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableITypeChipGroundingData.routing {chip : SupportedChip p}
    (contracts : ImmutableITypeChipGroundingData chip) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ (program : GuestProgram),
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact chip (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member
  exact contracts.routingLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableITypeChipGroundingData.readiness {chip : SupportedChip p}
    (contracts : ImmutableITypeChipGroundingData chip) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Assemble the complete grounding contract for a no-write immutable I-type chip. -/
theorem ImmutableITypeChipGroundingData.toContracts {chip : SupportedChip p}
    (data : ImmutableITypeChipGroundingData chip) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    exact rowWiring_immutableItype_of_shape data.memoryShape decoded proverData hchip real
      bounds (data.commit_eq decoded proverData hchip) decode.register_bounds.1
  assumptionsLocal := data.assumptionsLocal
  routingLocal := data.routingLocal
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨immutableItypeTouches (decoded.toChipRow proverData).view
      (decoded.ordinaryRowFacts proverData), .cons rfl (.cons rfl .nil), ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps := data.timestampBounds decoded proverData hchip byteG real
    exact rowAligned_immutableItype_of_shape data.memoryShape decoded proverData hchip real
      bounds timestamps decode.register_bounds.1
      (decode.register_bounds.2.1
        (by simpa only [programAccess, ProgramAccess.toRow] using
          data.memoryShape.imm_b_eq_zero decoded proverData hchip))

end ImmutableITypeContracts

/-! ## RAM load family constructor -/

section LoadMemoryContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for one normal register-writing load. The shared constructor owns the
three-message RAM/register pull set, the `+1/+3/+4` push set, exact Memory requirements, timestamp
ordering, and the aligned carrier. -/
structure LoadMemoryChipGroundingData (chip : SupportedChip p)
    (memoryShape : LoadMemoryInteractionShape chip) : Prop where
  migrated : chip.kind.advance.isSome = true
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      LoadMemoryTimestampBounds (decoded.toChipRow data).view
        (memoryShape.access decoded data)
  isRam : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      RamAccessIsRam (memoryShape.access decoded data)
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite
  imm_b_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0
  imm_c_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.adapter.imm_c = 1
  ram_unchanged : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (memoryShape.access decoded data).newValue =
        (memoryShape.access decoded data).priorValue
  assumptionsLocal : ChipAssumptionsLocalContract chip
  rdGuard_eq : chip.rdGuard = .nonX0
  routingFlagLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
        (decoded.toChipRow proverData).view.adapter.op_a_0 = 0

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem LoadMemoryChipGroundingData.assumptions {chip : SupportedChip p}
    {memoryShape : LoadMemoryInteractionShape chip}
    (contracts : LoadMemoryChipGroundingData chip memoryShape) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem LoadMemoryChipGroundingData.routingFlag {chip : SupportedChip p}
    {memoryShape : LoadMemoryInteractionShape chip}
    (contracts : LoadMemoryChipGroundingData chip memoryShape) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
        (decoded.toChipRow witness.data).view.adapter.op_a_0 = 0 := by
  intro witness constraints decoded hchip member
  exact contracts.routingFlagLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem LoadMemoryChipGroundingData.readiness {chip : SupportedChip p}
    {memoryShape : LoadMemoryInteractionShape chip}
    (contracts : LoadMemoryChipGroundingData chip memoryShape) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Assemble the complete grounding contract for a normal load. -/
theorem LoadMemoryChipGroundingData.toContracts {chip : SupportedChip p}
    {memoryShape : LoadMemoryInteractionShape chip}
    (data : LoadMemoryChipGroundingData chip memoryShape) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have rowConstraints := staticInputs.constraints
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have requirements := staticInputs.fullRequirements openInputs
    have producedEq := producedMemoryMessages_eq_of_loadShape memoryShape decoded
      proverData hchip real
    have writeMem : rtypeWriteMessage (decoded.toChipRow proverData).view ∈
        decoded.producedMemoryMessages proverData := by
      rw [producedEq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have writeU64 : Word.isU64 (decoded.toChipRow proverData).view.rdWrite :=
      producedMemoryMessages_isU64_of_fullRequirements decoded proverData requirements _
        writeMem
    exact rowWiring_loadRam_of_shape memoryShape decoded proverData hchip real bounds
      (data.commit_eq decoded proverData hchip)
      (data.imm_c_eq decoded proverData hchip)
      (data.isRam decoded proverData hchip rowConstraints real)
      (data.ram_unchanged decoded proverData hchip) decode.register_bounds.1 writeU64
  assumptionsLocal := data.assumptionsLocal
  routingLocal := by
    intro proverData decoded hchip rowConstraints real program decode
    unfold RdGuardFact
    rw [data.rdGuard_eq]
    apply decode.op_a_ne_zero_of_op_a_0_eq_zero
    simpa only [programAccess, ProgramAccess.toRow] using
      data.routingFlagLocal proverData decoded hchip rowConstraints real
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨ramItypeTouches (decoded.toChipRow proverData).view
      (memoryShape.access decoded proverData)
      (decoded.ordinaryRowFacts proverData)
      (rtypeWriteMessage (decoded.toChipRow proverData).view), .cons rfl (.cons rfl (.cons rfl .nil)), ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps :=
      data.timestampBounds decoded proverData hchip rowConstraints byteG real
    have isRam := data.isRam decoded proverData hchip rowConstraints real
    exact rowAligned_loadRam_of_shape memoryShape decoded proverData hchip real bounds
      timestamps isRam decode.register_bounds.1
      (decode.register_bounds.2.1 (data.imm_b_eq decoded proverData hchip))

end LoadMemoryContracts

/-! ## Immutable RAM-load family constructor -/

section ImmutableLoadMemoryContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for LoadX0. The RAM word and both register sources are read back
unchanged, and the architectural effect commits no register or RAM write. -/
structure ImmutableLoadMemoryChipGroundingData (chip : SupportedChip p)
    (memoryShape : ImmutableRamMemoryInteractionShape chip) : Prop where
  migrated : chip.kind.advance.isSome = true
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ImmutableRamTimestampBounds (decoded.toChipRow data).view
        (memoryShape.access decoded data)
  isRam : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      RamAccessIsRam (memoryShape.access decoded data)
  commit_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.noWrite
  imm_b_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0
  imm_c_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.adapter.imm_c = 1
  ram_unchanged : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (memoryShape.access decoded data).newValue =
        (memoryShape.access decoded data).priorValue
  assumptionsLocal : ChipAssumptionsLocalContract chip
  rdGuard_eq : chip.rdGuard = .onlyX0
  routingFlagLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = chip →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
        (decoded.toChipRow proverData).view.adapter.op_a_0 = 1

  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableLoadMemoryChipGroundingData.assumptions {chip : SupportedChip p}
    {memoryShape : ImmutableRamMemoryInteractionShape chip}
    (contracts : ImmutableLoadMemoryChipGroundingData chip memoryShape) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableLoadMemoryChipGroundingData.routingFlag {chip : SupportedChip p}
    {memoryShape : ImmutableRamMemoryInteractionShape chip}
    (contracts : ImmutableLoadMemoryChipGroundingData chip memoryShape) : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = chip →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
        (decoded.toChipRow witness.data).view.adapter.op_a_0 = 1 := by
  intro witness constraints decoded hchip member
  exact contracts.routingFlagLocal witness.data decoded hchip
      (decodedInstructionRow_constraints witness constraints decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem ImmutableLoadMemoryChipGroundingData.readiness {chip : SupportedChip p}
    {memoryShape : ImmutableRamMemoryInteractionShape chip}
    (contracts : ImmutableLoadMemoryChipGroundingData chip memoryShape) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Assemble the complete grounding contract for LoadX0. -/
theorem ImmutableLoadMemoryChipGroundingData.toContracts {chip : SupportedChip p}
    {memoryShape : ImmutableRamMemoryInteractionShape chip}
    (data : ImmutableLoadMemoryChipGroundingData chip memoryShape) :
    ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have rowConstraints := staticInputs.constraints
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    exact rowWiring_immutableLoadRam_of_shape memoryShape decoded proverData hchip real
      bounds (data.commit_eq decoded proverData hchip)
      (data.imm_c_eq decoded proverData hchip)
      (data.isRam decoded proverData hchip rowConstraints real)
      (data.ram_unchanged decoded proverData hchip) decode.register_bounds.1
  assumptionsLocal := data.assumptionsLocal
  routingLocal := by
    intro proverData decoded hchip rowConstraints real program decode
    unfold RdGuardFact
    rw [data.rdGuard_eq]
    apply decode.op_a_eq_zero_of_op_a_0_eq_one
    simpa only [programAccess, ProgramAccess.toRow] using
      data.routingFlagLocal proverData decoded hchip rowConstraints real
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨ramItypeTouches (decoded.toChipRow proverData).view
      (memoryShape.access decoded proverData)
      (decoded.ordinaryRowFacts proverData)
      (rtypeReadBackMessage (decoded.toChipRow proverData).view
        (decoded.toChipRow proverData).view.adapter.op_a
        (decoded.toChipRow proverData).view.adapter.op_a_memory 4), .cons rfl (.cons rfl (.cons rfl .nil)), ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps :=
      data.timestampBounds decoded proverData hchip rowConstraints byteG real
    have isRam := data.isRam decoded proverData hchip rowConstraints real
    exact rowAligned_immutableRam_of_shape memoryShape decoded proverData hchip real
      bounds timestamps isRam decode.register_bounds.1
      (decode.register_bounds.2.1
        (by simpa only [programAccess, ProgramAccess.toRow] using
          data.imm_b_eq decoded proverData hchip))

end ImmutableLoadMemoryContracts

/-! ## RAM-store family constructor -/

section StoreMemoryContracts

variable [Fact (2 ^ 25 < p)]

/-- Chip-specific residue for a genuine RAM store. Arithmetic remains in the chip `Spec`; the
shared constructor consumes only the resulting byte-addressed write, its cell-locality, and the
full-cell update equation needed by the machine memory model. -/
structure StoreMemoryChipGroundingData (chip : SupportedChip p)
    (memoryShape : ImmutableRamMemoryInteractionShape chip) : Prop where
  migrated : chip.kind.advance.isSome = true
  viewClockBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ViewClockBounds (decoded.toChipRow data).view
  timestampBounds : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      ImmutableRamTimestampBounds (decoded.toChipRow data).view
        (memoryShape.access decoded data)
  isRam : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
    (decoded.toChipRow data).view.is_real = 1 →
      RamAccessIsRam (memoryShape.access decoded data)
  imm_b_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0
  imm_c_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).view.adapter.imm_c = 1
  storeFacts : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    (decoded.toChipRow data).view.is_real = 1 →
    decoded.chip.kind.chipSpec (decoded.toChipRow data).inputs
      (decoded.toChipRow data).cols data →
      ∃ write : Trace.MemWrite (ZMod p),
        (decoded.toChipRow data).view.commit = Trace.CommitEffect.store write ∧
        write.InCell (ramCellOfAccess (memoryShape.access decoded data)) ∧
        RamCellUpdate write (ramCellOfAccess (memoryShape.access decoded data))
          (Word.toBitVec64 (memoryShape.access decoded data).priorValue)
          (Word.toBitVec64 (memoryShape.access decoded data).newValue)
  assumptionsLocal : ChipAssumptionsLocalContract chip
  rdGuard_eq : chip.rdGuard = .any
  readinessLocal : ChipReadinessLocalContract chip

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem StoreMemoryChipGroundingData.assumptions {chip : SupportedChip p}
    {memoryShape : ImmutableRamMemoryInteractionShape chip}
    (contracts : StoreMemoryChipGroundingData chip memoryShape) : ChipAssumptionsContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.assumptionsLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem StoreMemoryChipGroundingData.readiness {chip : SupportedChip p}
    {memoryShape : ImmutableRamMemoryInteractionShape chip}
    (contracts : StoreMemoryChipGroundingData chip memoryShape) : ChipReadinessContract chip := by
  intro witness constraints balanced decoded hchip member
  exact contracts.readinessLocal witness.data decoded hchip
      (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Assemble the complete grounding contract for a genuine RAM store. -/
theorem StoreMemoryChipGroundingData.toContracts {chip : SupportedChip p}
    {memoryShape : ImmutableRamMemoryInteractionShape chip}
    (data : StoreMemoryChipGroundingData chip memoryShape) : ChipGroundingContracts chip where
  migrated := data.migrated
  wiringLocal := by
    intro proverData decoded hchip staticInputs real program decode openInputs
    have rowConstraints := staticInputs.constraints
    have byteG := staticInputs.byte
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have chipSpec := staticInputs.chipSpec openInputs
    obtain ⟨write, commitEq, inCell, update⟩ :=
      data.storeFacts decoded proverData hchip real chipSpec
    have requirements := staticInputs.fullRequirements openInputs
    have producedEq := producedMemoryMessages_eq_of_immutableRamShape memoryShape decoded
      proverData hchip real
    have ramPushMem : ramPushMessage (decoded.toChipRow proverData).view
        (memoryShape.access decoded proverData) ∈
        decoded.producedMemoryMessages proverData := by
      rw [producedEq]
      exact List.mem_cons_self
    have newU64 : Word.isU64 (memoryShape.access decoded proverData).newValue := by
      have pushU64 := producedMemoryMessages_isU64_of_fullRequirements decoded proverData
        requirements _ ramPushMem
      simpa only [ramPushMessage, MemoryMsg.isU64] using pushU64
    exact rowWiring_storeRam_of_shape memoryShape decoded proverData hchip real bounds
      write commitEq (data.imm_c_eq decoded proverData hchip)
      (data.isRam decoded proverData hchip rowConstraints real) inCell update
      decode.register_bounds.1
      (decode.register_bounds.2.1
        (by simpa only [programAccess, ProgramAccess.toRow] using
          data.imm_b_eq decoded proverData hchip))
      newU64
  assumptionsLocal := data.assumptionsLocal
  routingLocal := by
    intro proverData decoded hchip rowConstraints real program decode
    unfold RdGuardFact
    rw [data.rdGuard_eq]
    trivial
  readinessLocal := data.readinessLocal
  rowAlignedLocal := by
    intro proverData decoded hchip real rowConstraints byteG program decode
    refine ⟨ramItypeTouches (decoded.toChipRow proverData).view
      (memoryShape.access decoded proverData)
      (decoded.ordinaryRowFacts proverData)
      (rtypeReadBackMessage (decoded.toChipRow proverData).view
        (decoded.toChipRow proverData).view.adapter.op_a
        (decoded.toChipRow proverData).view.adapter.op_a_memory 4), .cons rfl (.cons rfl (.cons rfl .nil)), ?_⟩
    have bounds := data.viewClockBounds decoded proverData hchip byteG real
    have timestamps :=
      data.timestampBounds decoded proverData hchip rowConstraints byteG real
    have isRam := data.isRam decoded proverData hchip rowConstraints real
    exact rowAligned_immutableRam_of_shape memoryShape decoded proverData hchip real
      bounds timestamps isRam decode.register_bounds.1
      (decode.register_bounds.2.1
        (by simpa only [programAccess, ProgramAccess.toRow] using
          data.imm_b_eq decoded proverData hchip))

end StoreMemoryContracts

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- Reassembling the four decoded limbs preserves the word. -/
theorem wordFour_eta (word : Word (ZMod p)) :
    (#v[word[0], word[1], word[2], word[3]] : Word (ZMod p)) = word := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

end SP1Clean.Soundness
