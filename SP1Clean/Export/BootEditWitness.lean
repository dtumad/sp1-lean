module

import SP1Clean.Export.BootEditCapacity
public import SP1Clean.Export.BootAdvice
public import SP1Clean.Export.BootChangeZero
public import SP1Clean.FormalModel.BootEditFrame
public import SP1Clean.Export.BootHeader
import SP1Clean.Proofs.Completeness.WriteStreamExecution
public import SP1Clean.Export.BootSlotCapacity

/-! # Packed boot submissions with one memory opening

Registers and RAM use a shared vector of tagged edits. The remaining private
control and host state has no other copy of either memory. The physical table
vector is unchanged. Both public sizes are known before the run.
-/

public section

open Clean

namespace SP1Clean.Export.BootExecution
open Air.Flat Semantics Machine FormalModel BootClaim
open NativeShard.SpatialReads.Payload

attribute [local irreducible] assembly

/-- Public capacities for physical rows, edits and private streams. -/
structure Layout where
  /-- Row capacities in the native registry order. -/
  tables : Vector Nat 130
  /-- Number of changed register or RAM words. -/
  words : Nat
  /-- Independent space for each queue and each output stream. -/
  advice : AdviceCapacity

/-- Public bounds for using the shared queue, stream and RAM opening.
They concern representation alone. Tighter layouts may reject some executions. -/
@[expose] def Layout.Safe (l : Layout) (c : BootClaim) : Prop :=
  l.advice.queue ≤ c.limits.boundaryBytes ∧ l.advice.output ≤ c.limits.boundaryBytes ∧
    c.limits.boundaryBytes + l.advice.queue + l.tables[87] < SP1Prime ∧
    l.advice.queue + l.tables[108] < SP1Prime ∧ l.tables[110] ≤ 2^27 ∧
    ∀ n ∈ l.tables.toList, n ≤ UInt64.size

instance (l : Layout) (c : BootClaim) : Decidable (l.Safe c) := by
  unfold Layout.Safe
  infer_instance

/-- Each queue and output also fits inside the complete boundary byte budget. -/
@[expose] def releaseLayout (c : BootClaim) : Layout :=
  ⟨releaseSlotBudget c, (BootProviders.releaseCapacity c).words,
    ⟨min (c.limits.liveHints + c.limits.liveHintBytes) c.limits.boundaryBytes,
      min c.limits.outputBytes c.limits.boundaryBytes⟩⟩

/-- All public checks hold throughout the existing release preset. -/
theorem releaseLayout_safe (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    (releaseLayout c).Safe c := by
  have slots : (releaseLayout c).tables[87] ≤ 2^26 := releaseSlotBudget_hintWords c preset
  have height : (releaseLayout c).tables[108] = 2^26 := releaseSlotBudget_snapshot c
  have bound : c.limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
  have cap : (releaseLayout c).advice.queue ≤ c.limits.boundaryBytes := Nat.min_le_right _ _
  have total : 2 * (2^29 + 124) + 2^26 < SP1Prime := by decide
  exact ⟨cap, Nat.min_le_right _ _, by omega, by omega, (releaseSlotBudget_blocks c).le,
    releaseSlotBudget_bounded c⟩

/-- The complete assignment. Only `edits` carries final memory advice. -/
structure EditWitness (c : BootClaim) (layout : Layout) where
  /-- Source suffix, endpoint streams and control data in bounded fields. -/
  advice : Advice layout.advice c.publicInputs.replies.length SP1Field
  /-- Shared by the endpoint decoder and the verifier's final-memory ports. -/
  edits : FinalMemoryChange.Opening layout.words SP1Field
  /-- Every physical row and its private occupancy bit. -/
  cells : Vector SP1Field (cellCount c layout.tables)

variable {c : BootClaim} {layout : Layout}

/-- The suffix belongs to the actual opening, including any unread entries. -/
@[expose] def EditWitness.hints (w : EditWitness c layout) : List Bytes :=
  Gadgets.ByteChunks.opened w.advice.source

/-- Decode the target's non-memory controls without a second host transcript. -/
@[expose] def EditWitness.endpoint (w : EditWitness c layout) : EndpointData c := w.advice.endpoint c

/-- Reconstruct the complete private provider boundary from the submitted fields. -/
@[expose] def EditWitness.packed (w : EditWitness c layout) : SlotWitness c layout.tables :=
  ⟨w.hints, w.endpoint.opening haltPc (endpointClock w.cells.toArray)
    (BootChangeCheck.entries w.edits), w.cells⟩

/-- Reconstruct the required header using the parked HALT PC and the terminal
clock read from the table assignment. No queue or host observation enters here. -/
@[expose] def bootHeader (c : BootClaim) (cells : Array SP1Field) : SP1PublicIO SP1Field :=
  SP1StateBoundary.ofEndpoints (c.boot []).clock (c.boot []).pc (endpointClock cells) haltPc
    c.exitCode.toNat c.commitments

/-- The header check depends only on the claim and physical cells for every
submission, even before checking its opening or row constraints. -/
theorem EditWitness.header_eq (w : EditWitness c layout) :
    (context c w.packed.hints w.packed.target).header = bootHeader c w.cells.toArray := by
  have endPC : w.packed.target.pc = haltPc := by
    change ((w.packed.endpoint.registers.restore c).get? .PC).getD 0 = _
    rw [BootRegisters.pc_restore]
    rfl
  change SP1StateBoundary.ofExecution (c.boot w.packed.hints) w.packed.target c.commitments = _
  rw [SP1StateBoundary.ofExecution, endPC]
  rfl

-- Keep the register argument abstract. Reducing the configured state itself
-- also unfolds the generated Sail initialization and the dense memory model.
private theorem capture_zero (s : SailState) (mem : ByteMemory) (zero : RegistersZero s) :
    (SailSnapshot.capture s mem).memorySnapshot = ⟨Vector.replicate 32 0, mem⟩ := by
  refine congrArg (fun r => MemorySnapshot.mk r mem) ?_
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, Vector.getElem_replicate]
  change (s.get_reg? (BitVec.ofNat 5 i)).getD 0 = 0
  rw [zero]
  rfl

/-- The public image and the actual boot state have identical memory,
independently of the input suffix, including all 32 zero registers. -/
theorem source_memory (c : BootClaim) (hs : List Bytes) :
    (c.boot hs).sail.memorySnapshot = c.image.memorySnapshot :=
  capture_zero _ c.image.initialMemory (Semantics.registersZero_configuredState c.image.entry)

/-- Extra controls outside the two final memory banks. The zero-register check
and the host assertion use the same fields that will be decoded into the target. -/
@[expose] def EditWitness.Controls (w : EditWitness c layout) : Prop :=
  (BootChangeZero.circuit layout.words).Spec w.edits ∧
  (Advice.circuit layout.advice c.publicInputs.replies.length).Spec w.advice

/-- The native checker validates the sparse patch before decoding the target. -/
@[expose] def EditWitness.Valid (w : EditWitness c layout) : Prop :=
  BootChangeCheck.Accepts c.image.memorySnapshot w.edits ∧ w.Controls

/-- Every checked assignment determines the endpoint memory. No independent
opening or assumption about the executed path is needed. -/
theorem EditWitness.memory (w : EditWitness c layout) (ok : w.Valid) :
    w.packed.target.sail.memorySnapshot =
      c.image.memorySnapshot.applyPatch (BootChangeCheck.entries w.edits) :=
  w.endpoint.snapshot_memory _ _ _ (BootChangeZero.valid c.image.memorySnapshot_realizes.valid ok.1 ok.2.1)

/-- Execute the structural checks directly on the submitted fields. -/
@[expose] def EditWitness.check (w : EditWitness c layout) : Bool :=
  BootChangeCheck.check c.image.memorySnapshot w.edits &&
    decide ((c.image.memorySnapshot.applyPatch (BootChangeCheck.entries w.edits)).registers[0] = 0) &&
    w.advice.check c && w.packed.check

theorem EditWitness.check_iff (w : EditWitness c layout) :
    w.check = true ↔ w.Valid ∧ w.packed.check = true := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, BootChangeCheck.check_iff,
    decide_eq_true_eq, Advice.check_iff, Valid, Controls]
  refine and_congr (and_assoc.trans (and_congr_right fun ok => and_congr ?_ Iff.rfl)) Iff.rfl
  exact (BootChangeZero.iff_valid c.image.memorySnapshot_realizes.valid ok).symm

/-- Pack the temporary interpreter output before discarding it. Neither the
interpreter snapshot nor a second GPR vector enters the submission. -/
@[expose] def packEdits? (layout : Layout) (t : ExecutionSnapshot) (w : OpenedWitness c) :
    Option (EditWitness c layout) :=
  if layout.words < SP1Prime ∧ Advice.Fits layout.advice w.hints (EndpointData.ofOpening c w.endpoint) then
    if fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) layout.tables) then
      (c.image.memorySnapshot.openPatch? t.sail.memorySnapshot layout.words).map fun slots =>
        ⟨Advice.pack layout.advice w.hints (EndpointData.ofOpening c w.endpoint),
          slots.map FinalMemoryChange.encodeSlot,
          (w.toSlots layout.tables fit).cells⟩
    else none
  else none

/-- One run of the boot interpreter and one invocation of the row compiler. -/
@[expose] def compileEdits? (c : BootClaim) (layout : Layout) (hs : List Bytes) : Option (EditWitness c layout) :=
  (compileTrace? c hs).bind fun (t, w) => packEdits? layout t w

-- Requests are exactly the supplied reply prefix. The two lists cannot be
-- opened independently, even when a guest reads only part of its input.
private theorem hookPrefix {t : ExecutionSnapshot} {hs : List Bytes} {w : OpenedWitness c}
    (made : compileTrace? c hs = some (t, w)) :
    ∃ used : List HookReply, c.publicInputs.replies = used ++ t.host.replies ∧
      t.host.requests = used.map HookReply.request := by
  have generated : compileOpened? c hs = some w := by rw [compileOpened?, made]; rfl
  have path := (w.native.execution_of_check (compileOpened?_accepted generated).2).1.1.1.1.2
  have streams := WriteEffects.execution_streams path
  have same : w.native.target.host = t.host := by
    obtain ⟨_, _, obs, eq, _⟩ := compileTrace?_source made
    change (w.endpoint.snapshot c).host = t.host
    rw [eq, TargetOpening.snapshot_host c t obs]
  let src := (c.boot w.hints).host
  change (WriteStreams.fromEndpoints src w.native.target.host).Binds src w.native.target.host at streams
  rw [same] at streams
  exact ⟨_, streams.replies, streams.requests⟩

/-- A successful compilation reconstructs exactly the original packed fields,
private hints and endpoint. In particular all physical checks see the same data. -/
theorem compileEdits?_source {hs : List Bytes} {w : EditWitness c layout}
    (made : compileEdits? c layout hs = some w) :
    w.Valid ∧ compileSlots? c layout.tables hs = some w.packed := by
  obtain ⟨⟨t, native⟩, built, packed⟩ := Option.bind_eq_some_iff.mp made
  change packEdits? layout t native = some w at packed
  have endpoint := (compileTrace?_source built).2.2.2.1
  have generated : compileOpened? c hs = some native := by rw [compileOpened?, built]; rfl
  unfold packEdits? at packed
  split at packed
  next room =>
    obtain ⟨small, capacity⟩ := room
    split at packed
    next fit =>
      obtain ⟨slots, opened, rfl⟩ := Option.map_eq_some_iff.mp packed
      have accepts : BootChangeCheck.Accepts c.image.memorySnapshot
          (slots.map FinalMemoryChange.encodeSlot) := by
        refine (BootChangeCheck.accepts_iff ..).mpr ⟨small, slots, rfl, ?_⟩
        rw [MemorySnapshot.openPatch?_entries opened, MemorySnapshot.minimalPatch_patch]
      refine ⟨⟨accepts, BootChangeZero.of_opened c.image.memorySnapshot_realizes.valid
        t.sail.memorySnapshot_valid opened, Advice.valid_pack capacity⟩, ?_⟩
      let cells := (native.toSlots layout.tables fit).cells.toArray
      have equal : (EndpointData.ofOpening c native.endpoint).opening haltPc (endpointClock cells)
          (BootChangeCheck.entries (slots.map FinalMemoryChange.encodeSlot)) = native.endpoint := by
        obtain ⟨pc, clock⟩ := read_controls (caps := layout.tables) generated fit
        obtain ⟨used, replies, requests⟩ := hookPrefix built
        dsimp only [cells]
        rw [pc, clock, BootChangeCheck.entries_encode, MemorySnapshot.openPatch?_entries opened, endpoint]
        exact EndpointData.opening_ofSnapshot c t used replies requests
      rw [compileSlots?, generated]
      dsimp only [EditWitness.packed, EditWitness.hints, EditWitness.endpoint]
      rw [(Advice.unpack capacity).1, (Advice.unpack capacity).2, equal]
      have fits : SlotEnsemble.Fits native.rows
          (capacities (context c native.hints (native.endpoint.snapshot c)) layout.tables) := fit
      rw [dite_eq_left fits]
      rfl
    next => contradiction
  next => contradiction

/-- The host is one summand of the complete endpoint payload. -/
theorem host_cost_le {s : ExecutionSnapshot} {l : ResourceLimits} (h : s.resources.Fits l) :
    s.host.payloadCost ≤ l.boundaryBytes := by
  have total := h .boundaryBytes
  rw [ExecutionSnapshot.resources, ResourceLimits.ceiling] at total
  omega

/-- Each hint's eight-byte length prefix pays for its single tape marker,
including when the hint is empty. -/
theorem queue_cost_le {s : ExecutionSnapshot} {l : ResourceLimits} (h : s.resources.Fits l) :
    Gadgets.ByteChunks.cost s.host.io.hints ≤ l.boundaryBytes := by
  have paid (hs : List Bytes) : Gadgets.ByteChunks.cost hs ≤ hintPayloadCost hs := by
    change hs.length + (hs.map List.length).sum ≤ 8 + (hs.map fun bs => 8 + bs.length).sum
    rw [List.sum_map_add, List.map_const', List.sum_replicate_nat]
    omega
  have host := host_cost_le h
  unfold HostState.payloadCost at host
  exact (paid s.host.io.hints).trans (by omega)

private theorem advice_bounds (c : BootClaim) {s : ExecutionSnapshot} (h : s.resources.Fits c.limits) :
    Gadgets.ByteChunks.cost s.host.io.hints ≤ (releaseLayout c).advice.queue ∧
    s.host.stdout.length + s.host.stderr.length ≤ (releaseLayout c).advice.output := by
  refine ⟨le_min (Nat.add_le_add (h .liveHints) (h .liveHintBytes)) (queue_cost_le h), le_min ?_ ?_⟩
  · have total := h .outputBytes
    rw [ExecutionSnapshot.resources, ResourceLimits.ceiling] at total
    omega
  · have host := host_cost_le h
    simp only [HostState.payloadCost, bytePayloadCost] at host
    omega

/-- The private suffix fits in the incoming queue's allocation. The outgoing
queue and both diagnostic streams fit independently at the same public bounds. -/
theorem compiled_advice_fits {hs : List Bytes} {w : OpenedWitness c}
    (made : compileOpened? c hs = some w) :
    Advice.Fits (releaseLayout c).advice w.hints (EndpointData.ofOpening c w.endpoint) := by
  have run := (w.native.execution_of_check (compileOpened?_accepted made).2).1.1.1
  have incoming : Gadgets.ByteChunks.cost (c.publicInputs.hints ++ w.hints) ≤
      (releaseLayout c).advice.queue := (advice_bounds c run.boundaryBounds.1).1
  obtain ⟨retained, output⟩ := advice_bounds c run.boundaryBounds.2.1
  refine ⟨le_trans ?_ incoming, retained, (Nat.le_add_right ..).trans output,
    (Nat.le_add_left ..).trans output⟩
  simp only [Gadgets.ByteChunks.cost, List.length_append, List.map_append, List.sum_append]
  omega

/-- The independent public bounds suffice for every executing suffix. -/
theorem compileEdits?_release_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    (compileEdits? c (releaseLayout c) hs).isSome = true ↔ c.Executes hs := by
  rw [← compileOpened?_isSome_iff c preset hs]
  cases made : compileTrace? c hs with
  | none => simp [compileEdits?, compileOpened?, made]
  | some pair =>
    obtain ⟨t, w⟩ := pair
    have opened : compileOpened? c hs = some w := by rw [compileOpened?, made]; rfl
    obtain ⟨small, fits⟩ := BootChangeCheck.compiled_fits preset made
    change (releaseLayout c).words < SP1Prime at small
    change (c.image.memorySnapshot.openPatch? t.sail.memorySnapshot (releaseLayout c).words).isSome = true at fits
    have fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) (releaseLayout c).tables) :=
      compiled_slots_fit preset opened
    rw [opened, compileEdits?, made, Option.bind_some]
    change (packEdits? (releaseLayout c) t w).isSome = true ↔ _
    rw [packEdits?, ite_eq_left ⟨small, compiled_advice_fits opened⟩, dite_eq_left fit, Option.isSome_map, fits]
    rfl

end SP1Clean.Export.BootExecution
