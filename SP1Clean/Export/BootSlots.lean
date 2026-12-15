import SP1Clean.Export.BootExecution
import SP1Clean.Circuits.Channels.FinalMemoryOpening
import ToClean.Air.SlotCircuit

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

/-- Decode any accepted padded submission back to the same Sail/PolyFun boot execution. -/
theorem SlotWitness.sound {c : BootClaim} {caps : Vector Nat 130} {w : SlotWitness c caps}
    (accepted : w.Accepted) : c.Executes w.hints := by
  let ctx := context c w.hints w.target
  let hs := capacities ctx caps
  let env := Environment.fromArray w.cells.toArray (.empty _)
  obtain ⟨_, header, ok, calls, located, obs⟩ := accepted
  obtain ⟨_, rows, built, native⟩ := (SlotEnsemble.accepts_iff (assembly ctx) (lookupFree ctx) hs w.cells).mp ok
  obtain ⟨head, cells⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
  have inside : ecallPosition < rows.tables.length := by rw [← rows.same_length, table_count]; decide
  change (SlotEnsemble.rows (assembly ctx) hs env)[ecallPosition]? = some calls at located
  rw [← cells, List.getElem?_map, List.getElem?_eq_getElem inside] at located
  cases Option.some.inj located
  have checked : checkRows c w.hints w.target rows = true := by
    simp only [checkRows,checkRowsOn,checkHeader,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff]
    exact ⟨⟨obs,head.trans header⟩,native⟩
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
  obtain ⟨header, cells, _⟩ := SlotEnsemble.opens_assignment w.rows hs fit
  have ok := SlotEnsemble.accepts_assignment_iff w.rows (lookupFree ctx) hs fit
  have inside : ecallPosition < w.rows.tables.length := by rw [← w.rows.same_length, table_count]; decide
  simp only [OpenedWitness.toSlots, SlotWitness.target, SlotWitness.Accepted, SlotWitness.AcceptedUsing]
  rw [header, cells, ok, List.getElem?_map, List.getElem?_eq_getElem inside]
  simp only [Option.map_some, Option.some.injEq, exists_eq_left', checkRows, checkRowsOn, checkHeader, Bool.and_eq_true,
    decide_eq_true_eq, ProvableType.toElements_inj_iff, description]
  rw [← EnsembleCheck.checkWitness]
  tauto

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
    exact ⟨w.hints, w.sound valid⟩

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
