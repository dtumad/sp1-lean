import SP1Clean.Export.BootEditCapacity
import SP1Clean.Export.BootChangeZero
import SP1Clean.FormalModel.BootEditFrame

/-! # Packed boot submissions with one memory opening

Registers and RAM use a shared vector of tagged edits. The remaining private
control and host state has no other copy of either memory. The physical table
vector is unchanged. Both public sizes are known before the run.
-/

namespace SP1Clean.Export.BootExecution
open Air.Flat Semantics Machine FormalModel BootClaim
open NativeShard.SpatialReads.Payload

private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] assembly

/-- The physical row budget and the independent number of edit slots. -/
structure Layout where
  /-- Row capacities in the native registry order. -/
  tables : Vector Nat 130
  /-- Number of changed register or RAM words. -/
  words : Nat

/-- Cover all runs in the original preset, using only public data. -/
def releaseLayout (c : BootClaim) : Layout :=
  ⟨releaseSlotBudget c, (BootProviders.releaseCapacity c).words⟩

/-- The complete assignment. Only `edits` carries final memory advice. -/
structure EditWitness (c : BootClaim) (layout : Layout) where
  /-- The same private suffix that the boot extractor returns. -/
  hints : List Bytes
  /-- Private control and host fields. -/
  endpoint : EndpointData
  /-- Shared by the endpoint decoder and the verifier's final-memory ports. -/
  edits : FinalMemoryChange.Opening layout.words Fp
  /-- Every physical row and its private occupancy bit. -/
  cells : Vector Fp (cellCount c layout.tables)

variable {c : BootClaim} {layout : Layout}

/-- Reconstruct the complete private provider boundary from the submitted fields. -/
def EditWitness.packed (w : EditWitness c layout) : SlotWitness c layout.tables :=
  ⟨w.hints, w.endpoint.opening c (BootChangeCheck.entries w.edits), w.cells⟩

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
  capture_zero _ c.image.initialMemory (Soundness.Target.registersZero_configuredState c.image.entry)

/-- Both arithmetic checks refer to this same vector. -/
def EditWitness.Valid (w : EditWitness c layout) : Prop :=
  BootChangeCheck.Accepts c.image.memorySnapshot w.edits ∧ (BootChangeZero.circuit layout.words).Spec w.edits

/-- Every checked assignment determines the endpoint memory. No independent
opening or assumption about the executed path is needed. -/
theorem EditWitness.memory (w : EditWitness c layout) (ok : w.Valid) :
    w.packed.target.sail.memorySnapshot =
      c.image.memorySnapshot.applyPatch (BootChangeCheck.entries w.edits) :=
  w.endpoint.snapshot_memory c _ (BootChangeZero.valid c.image.memorySnapshot_realizes.valid ok.1 ok.2)

/-- Execute the structural checks directly on the submitted fields. -/
def EditWitness.check (w : EditWitness c layout) : Bool :=
  BootChangeCheck.check c.image.memorySnapshot w.edits &&
    decide ((c.image.memorySnapshot.applyPatch (BootChangeCheck.entries w.edits)).registers[0] = 0) &&
    w.packed.check

theorem EditWitness.check_iff (w : EditWitness c layout) :
    w.check = true ↔ w.Valid ∧ w.packed.check = true := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, BootChangeCheck.check_iff, decide_eq_true_eq, Valid]
  refine and_congr (and_congr_right fun ok => ?_) Iff.rfl
  exact (BootChangeZero.iff_valid c.image.memorySnapshot_realizes.valid ok).symm

/-- Pack the temporary interpreter output before discarding it. Neither the
interpreter snapshot nor a second GPR vector enters the submission. -/
def packEdits? (layout : Layout) (t : ExecutionSnapshot) (w : OpenedWitness c) :
    Option (EditWitness c layout) :=
  if layout.words < SP1Prime then
    if fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) layout.tables) then
      (c.image.memorySnapshot.openPatch? t.sail.memorySnapshot layout.words).map fun slots =>
        ⟨w.hints, EndpointData.ofOpening w.endpoint, slots.map FinalMemoryChange.encodeSlot,
          (w.toSlots layout.tables fit).cells⟩
    else none
  else none

/-- One run of the boot interpreter and one invocation of the row compiler. -/
def compileEdits? (c : BootClaim) (layout : Layout) (hs : List Bytes) : Option (EditWitness c layout) :=
  (compileTrace? c hs).bind fun (t, w) => packEdits? layout t w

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
  next small =>
    split at packed
    next fit =>
      obtain ⟨slots, opened, rfl⟩ := Option.map_eq_some_iff.mp packed
      have accepts : BootChangeCheck.Accepts c.image.memorySnapshot
          (slots.map FinalMemoryChange.encodeSlot) := by
        refine (BootChangeCheck.accepts_iff ..).mpr ⟨small, slots, rfl, ?_⟩
        rw [MemorySnapshot.openPatch?_entries opened, MemorySnapshot.minimalPatch_patch]
      refine ⟨⟨accepts, BootChangeZero.of_opened c.image.memorySnapshot_realizes.valid
        t.sail.memorySnapshot_valid opened⟩, ?_⟩
      have equal : (EndpointData.ofOpening native.endpoint).opening c
          (BootChangeCheck.entries (slots.map FinalMemoryChange.encodeSlot)) = native.endpoint := by
        rw [BootChangeCheck.entries_encode, MemorySnapshot.openPatch?_entries opened, endpoint]
        exact EndpointData.opening_ofSnapshot c t
      rw [compileSlots?, generated]
      dsimp only [EditWitness.packed]
      rw [equal]
      have fits : SlotEnsemble.Fits native.rows
          (capacities (context c native.hints (native.endpoint.snapshot c)) layout.tables) := fit
      rw [dite_eq_left fits]
      rfl
    next => contradiction
  next => contradiction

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
    rw [packEdits?, ite_eq_left small, dite_eq_left fit, Option.isSome_map, fits]
    rfl

end SP1Clean.Export.BootExecution
