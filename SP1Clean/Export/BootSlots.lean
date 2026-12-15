import SP1Clean.Export.BootExecution
import SP1Clean.Circuits.Channels.FinalMemoryOpening
import ToClean.Air.SlotCircuit
import ToClean.Air.SlotCheck

/-! # A boot witness with verifier-chosen table capacities

The public slot budget assigns one capacity to each of the 130 installed tables.
The private assignment contains its occupancy and all cells. The verifier reads declaration
presence and native channels from the same opened rows.
-/

namespace SP1Clean.Export.BootExecution
open Air.Flat Semantics Machine FormalModel FormalModel.Shard
open NativeShard.SpatialReads.Payload

attribute [local irreducible] assembly

/-- Transport the public registry's capacities to the installed table indices. -/
def capacities (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :
    Vector Nat (assembly ctx).tables.length := caps.cast (table_count ctx).symm

/-- Field layout for one installation at the public physical capacities. -/
abbrev SlotInput (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :=
  fields (SlotEnsemble.width (assembly ctx) (capacities ctx caps))

/-- The slot counts are fixed outside the prover. The underlying native provider
installation is still specialized to private hints and the outgoing snapshot. -/
structure SlotWitness (c : BootClaim) (caps : Vector Nat 130) where
  /-- Private suffix of the host hint queue. -/
  hints : List Bytes
  /-- Private state and changed RAM words over the public boot image. -/
  endpoint : BootClaim.TargetOpening
  /-- The leading header and the occupancy flags and physical cells of all tables. -/
  cells : SlotInput (context c hints (endpoint.snapshot c)) caps (ZMod SP1Prime)

/-- Reconstruct the boot endpoint used by the native slot installation. -/
def SlotWitness.target {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps) := w.endpoint.snapshot c

/-- The boot observations and header refer to this physical submission.
The supplied predicate checks the physical fields of its complete installation. -/
def SlotWitness.AcceptedUsing {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps)
    (check : SlotInput (context c w.hints w.target) caps (ZMod SP1Prime) → Prop) : Prop :=
  let ctx := context c w.hints w.target
  let hs := capacities ctx caps
  let env := Environment.fromArray w.cells.toArray (.empty _)
  c.image.memorySnapshot.minimalPatch w.endpoint.entries = true ∧
    SlotEnsemble.header SP1PublicIO env = ctx.header ∧
    check w.cells ∧ ∃ calls, (SlotEnsemble.rows (assembly ctx) hs env)[ecallPosition]? = some calls ∧
      c.observesCalls w.target.host (NativeShard.SpatialReads.callsOfRows calls) = true

/-- Check the complete native slot layout and its public boot observations. -/
def SlotWitness.Accepted {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps) : Prop :=
  let ctx := context c w.hints w.target
  w.AcceptedUsing (SlotEnsemble.Accepts (assembly ctx) (capacities ctx caps))

/-- A successful arithmetic setup can directly replace the native table checks
in the boot statement at the same capacities and installed provider values. -/
theorem SlotWitness.acceptedUsing_iff {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps)
    (a : FormalAssertion (ZMod SP1Prime) (SlotInput (context c w.hints w.target) caps))
    (built : SlotEnsemble.circuit? (assembly (context c w.hints w.target))
      (capacities (context c w.hints w.target) caps) = some a) : w.AcceptedUsing a.Spec ↔ w.Accepted := by
  unfold SlotWitness.Accepted SlotWitness.AcceptedUsing
  rw [SlotEnsemble.circuit?_accepts_iff built w.cells]

/-- Check precisely the selected rows of the submitted assignment. Evaluating
the occupied ledger avoids materializing a zero-weight event for every vacant slot. -/
def SlotWitness.check {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps) : Bool :=
  let ctx := context c w.hints w.target
  let env := Environment.fromArray w.cells.toArray (.empty _)
  decide (ProvableType.toElements (SlotEnsemble.header SP1PublicIO env) = ProvableType.toElements ctx.header) &&
    SlotEnsemble.checkWith (assembly ctx) (capacities ctx caps) w.cells (checkRows c w.hints w.target)

/-- The early header test skips table assembly on malformed public inputs. -/
private theorem SlotWitness.check_eq {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps) :
    let ctx := context c w.hints w.target
    w.check = SlotEnsemble.checkWith (assembly ctx) (capacities ctx caps) w.cells
      (checkRows c w.hints w.target) := by
  intro ctx
  apply Bool.eq_iff_iff.mpr
  rw [SlotWitness.check, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  refine ⟨And.right, fun valid => ⟨?_, valid⟩⟩
  obtain ⟨_, rows, built, checked⟩ := (SlotEnsemble.checkWith_iff (assembly ctx) (capacities ctx caps)
    w.cells (checkRows c w.hints w.target)).mp valid
  simp only [checkRows, checkRowsOn, checkHeader, Bool.and_eq_true, decide_eq_true_eq,
    ProvableType.toElements_inj_iff] at checked
  exact ((WitnessGeneration.assembleCells?_eq_some_iff ..).mp built).1.symm.trans checked.1.2

/-- The same header, local equations and channel balances can be combined with
any declaration test that agrees on authenticated ECALL rows. -/
theorem SlotWitness.check_iff {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps)
    (flags : List (Array (ZMod SP1Prime)) → Prop)
    (agree : ∀ rows : EnsembleWitness (assembly (context c w.hints w.target)),
      rows.publicInput = (context c w.hints w.target).header →
      (description (context c w.hints w.target)).checkWitness rows = true →
      let calls := (rows.tables[ecallPosition]'(by rw [← rows.same_length, table_count]; decide)).table
      flags calls ↔ c.observesCalls w.target.host (NativeShard.SpatialReads.callsOfRows calls) = true) :
    let ctx := context c w.hints w.target
    let hs := capacities ctx caps
    let env := Environment.fromArray w.cells.toArray (.empty _)
    w.check = true ↔ SlotEnsemble.header SP1PublicIO env = ctx.header ∧
      SlotEnsemble.Accepts (assembly ctx) hs w.cells ∧
      ∃ calls, (SlotEnsemble.rows (assembly ctx) hs env)[ecallPosition]? = some calls ∧ flags calls := by
  intro ctx hs env
  have recover (rows : EnsembleWitness (assembly ctx))
      (built : WitnessGeneration.assembleCells? (assembly ctx) (SlotEnsemble.header SP1PublicIO env)
        (SlotEnsemble.rows (assembly ctx) hs env) = some rows)
      (hd : SlotEnsemble.header SP1PublicIO env = ctx.header)
      (native : (description ctx).checkWitness rows = true) :
      (∃ calls, (SlotEnsemble.rows (assembly ctx) hs env)[ecallPosition]? = some calls ∧ flags calls) ↔
        checkRows c w.hints w.target rows = true := by
    obtain ⟨head, cells⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    have inside : ecallPosition < rows.tables.length := by rw [← rows.same_length, table_count]; decide
    rw [← cells, List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some]
    simp only [Option.some.injEq, exists_eq_left', agree rows (head.trans hd) native,
      checkRows, checkRowsOn, checkHeader, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
    exact ⟨fun h => ⟨⟨h, head.trans hd⟩, native⟩, fun h => h.1.1⟩
  have ok := SlotEnsemble.accepts_iff (assembly ctx) (lookupFree ctx) hs w.cells
  have read := SlotEnsemble.checkWith_iff (assembly ctx) hs w.cells (checkRows c w.hints w.target)
  rw [w.check_eq]
  refine read.trans ?_
  constructor
  · rintro ⟨mask, rows, built, valid⟩
    have full := valid
    simp only [checkRows, checkRowsOn, checkHeader, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff] at full
    have hd := ((WitnessGeneration.assembleCells?_eq_some_iff ..).mp built).1.symm.trans full.1.2
    exact ⟨hd, ok.mpr ⟨mask, rows, built, full.2⟩, (recover rows built hd full.2).mpr valid⟩
  · rintro ⟨hd, accepted, obs⟩
    obtain ⟨mask, rows, built, native⟩ := ok.mp accepted
    exact ⟨mask, rows, built, (recover rows built hd native).mp obs⟩

theorem SlotWitness.accepted_iff {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps) :
    w.Accepted ↔ c.image.memorySnapshot.minimalPatch w.endpoint.entries = true ∧ w.check = true := by
  apply and_congr_right
  intro _
  exact (w.check_iff (fun calls => c.observesCalls w.target.host
    (NativeShard.SpatialReads.callsOfRows calls) = true) (fun _ _ _ => Iff.rfl)).symm

/-- Decode any accepted padded submission back to the same Sail/PolyFun boot execution. -/
theorem SlotWitness.sound {c : BootClaim} {caps : Vector Nat 130} {w : SlotWitness c caps}
    (accepted : w.check = true) : c.Executes w.hints := by
  let ctx := context c w.hints w.target
  rw [w.check_eq] at accepted
  obtain ⟨_, _, _, checked⟩ := (SlotEnsemble.checkWith_iff (assembly ctx) (capacities ctx caps)
    w.cells (checkRows c w.hints w.target)).mp accepted
  exact checkRows_sound checked

/-- Encode the original witness into fixed capacities; the validity equivalence
below requires that the native arrays fit without truncation. -/
def OpenedWitness.toSlots {c : BootClaim} (w : OpenedWitness c) (caps : Vector Nat 130)
    (_fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) caps)) : SlotWitness c caps :=
  let hs := capacities (context c w.hints (w.endpoint.snapshot c)) caps
  ⟨w.hints, w.endpoint, ⟨SlotEnsemble.assignment w.rows hs, SlotEnsemble.assignment_size w.rows hs⟩⟩

/-- Honest packing preserves both directions of the native boot checker. -/
theorem OpenedWitness.toSlots_iff {c : BootClaim} (w : OpenedWitness c) (caps : Vector Nat 130)
    (fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) caps)) :
    (w.toSlots caps fit).Accepted ↔ c.image.memorySnapshot.minimalPatch w.endpoint.entries = true ∧
      checkRows c w.hints (w.endpoint.snapshot c) w.rows = true := by
  let ctx := context c w.hints (w.endpoint.snapshot c)
  let hs := capacities ctx caps
  obtain ⟨header, cells, mask⟩ := SlotEnsemble.opens_assignment w.rows hs fit
  rw [SlotWitness.accepted_iff]
  apply and_congr_right
  intro _
  rw [SlotWitness.check_eq]
  change SlotEnsemble.checkWith (assembly ctx) hs ⟨_, SlotEnsemble.assignment_size w.rows hs⟩
    (checkRows c w.hints (w.endpoint.snapshot c)) = true ↔ _
  have h := SlotEnsemble.checkWith_iff (assembly ctx) hs ⟨_, SlotEnsemble.assignment_size w.rows hs⟩
    (checkRows c w.hints (w.endpoint.snapshot c))
  dsimp only at h
  rw [h, and_iff_right mask, header, cells, WitnessGeneration.assembleCells?_of_witness]
  simp

/-- Execute the public claim and construct its padded field assignment. A budget
that cannot hold the generated native rows is rejected before packing. -/
def compileSlots? (c : BootClaim) (caps : Vector Nat 130) (hints : List Bytes) : Option (SlotWitness c caps) :=
  match compileOpened? c hints with
  | none => none
  | some w => if fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) caps)
      then some (w.toSlots caps fit) else none

/-- Every successful public-capacity compilation produces a passing boot witness. -/
theorem compileSlots?_accepted {c : BootClaim} {caps : Vector Nat 130} {hints : List Bytes}
    {w : SlotWitness c caps} (built : compileSlots? c caps hints = some w) : w.Accepted := by
  unfold compileSlots? at built
  split at built
  next => contradiction
  next native source =>
    split at built
    next fit =>
      cases built
      obtain ⟨minimal,checked⟩ := compileOpened?_accepted source
      exact (native.toSlots_iff caps fit).mpr ⟨minimal, native.native.checkRows_of_check checked⟩
    next => contradiction

/-- A uniform public ceiling preserving every native table's intrinsic row-index
domain. Practical circuits can use tighter per-table bounds with `toSlots_iff`. -/
theorem language_iff_slots (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w : SlotWitness c (Vector.replicate 130 UInt64.size), w.Accepted := by
  constructor
  · rintro ⟨hints,run⟩
    obtain ⟨w,made⟩ := Option.isSome_iff_exists.mp ((compileOpened?_isSome_iff c budget hints).mpr run)
    obtain ⟨minimal,valid⟩ := compileOpened?_accepted made
    let caps := Vector.replicate 130 UInt64.size
    have fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) caps) := by
      rintro ⟨t, n⟩ mem
      have hn := (List.of_mem_zip mem).2
      have eqn : n = UInt64.size := by simpa [capacities, caps] using hn
      exact eqn ▸ t.length_le
    exact ⟨w.toSlots caps fit, (w.toSlots_iff caps fit).mpr ⟨minimal, w.native.checkRows_of_check valid⟩⟩
  · rintro ⟨w, valid⟩
    exact ⟨w.hints, w.sound (w.accepted_iff.mp valid).2⟩

/-- Extract the native final-memory producers at their original weights. The verifier
demand is constructed separately from the sparse opening over the public boot image. -/
def Witness.finalMemoryProducers {c : BootClaim} (w : Witness c) : List (Interaction (ZMod SP1Prime)) :=
  let ch := (FinalMemoryChange.channel (p := SP1Prime)).toRaw
  w.rows.tables.flatMap fun t => t.interactions.filter (·.channel.name == ch.name)

/-- The same two public capacities select the same Clean balance circuit for every
branch. The native encoder checks the sparse opening before populating that circuit. -/
def Witness.finalMemoryInput? {c : BootClaim} (w : Witness c) (changes producers : Nat) := do
  let source := c.image.memorySnapshot
  let slots ← source.openPatch? w.target.sail.memorySnapshot changes
  FinalMemoryChange.input? source slots producers w.finalMemoryProducers

end SP1Clean.Export.BootExecution
