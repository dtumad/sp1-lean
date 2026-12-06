import SP1Clean.Export.BootExecution
import SP1Clean.Circuits.Channels.FinalMemoryOpening
import ToClean.Air.SlotCircuit

/-! # A boot witness with verifier-chosen table capacities

The public slot budget assigns one capacity to each of the 130 installed tables.
The private assignment contains its occupancy and all cells; the ECALL tape and
native channel checks consume the same opened rows.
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
  /-- Ordered execution labels, including the terminating HALT. -/
  events : List ExecutionEvent
  /-- Final realized guest and host state. -/
  target : ExecutionSnapshot
  /-- The leading header and the occupancy flags and physical cells of all tables. -/
  cells : SlotInput (context c hints target) caps (ZMod SP1Prime)

/-- The boot observations, header and ECALL tape all refer to this submission.
The supplied predicate checks the physical fields of its complete installation. -/
def SlotWitness.AcceptedUsing {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps)
    (check : SlotInput (context c w.hints w.target) caps (ZMod SP1Prime) → Prop) : Prop :=
  let ctx := context c w.hints w.target
  let hs := capacities ctx caps
  let env := Environment.fromArray w.cells.toArray (.empty _)
  c.observes w.target.host w.events = true ∧ SlotEnsemble.header SP1PublicIO env = ctx.header ∧
    check w.cells ∧ ∃ calls, (SlotEnsemble.rows (assembly ctx) hs env)[58]? = some calls ∧
      EventTape.check ctx.source.clock ctx.target.clock (NativeShard.SpatialReads.callsOfRows calls) w.events = true

/-- Check the complete native slot layout along with the boot and event observations. -/
def SlotWitness.Accepted {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps) : Prop :=
  let ctx := context c w.hints w.target
  w.AcceptedUsing (SlotEnsemble.Accepts (assembly ctx) (capacities ctx caps))

/-- A successful arithmetic setup can directly replace the native table checks
in the boot statement at the same capacities and installed provider values. -/
theorem SlotWitness.acceptedUsing_iff {c : BootClaim} {caps : Vector Nat 130} (w : SlotWitness c caps)
    (a : FormalAssertion (ZMod SP1Prime) (SlotInput (context c w.hints w.target) caps))
    (built : SlotEnsemble.circuit? (assembly (context c w.hints w.target))
      (capacities (context c w.hints w.target) caps) = some a) : w.AcceptedUsing a.Spec ↔ w.Accepted := by
  simp only [SlotWitness.Accepted, SlotWitness.AcceptedUsing, SlotEnsemble.circuit?_accepts_iff built]

/-- Decode any accepted padded submission back to the same Sail/PolyFun boot execution. -/
theorem SlotWitness.sound {c : BootClaim} {caps : Vector Nat 130} {w : SlotWitness c caps}
    (accepted : w.Accepted) : c.Executes w.hints := by
  let ctx := context c w.hints w.target
  let hs := capacities ctx caps
  let env := Environment.fromArray w.cells.toArray (.empty _)
  obtain ⟨obs, header, ok, calls, located, tape⟩ := accepted
  obtain ⟨_, rows, built, native⟩ := (SlotEnsemble.accepts_iff (assembly ctx) (lookupFree ctx) hs w.cells).mp ok
  obtain ⟨head, cells⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
  have inside : 58 < rows.tables.length := by rw [← rows.same_length, table_count]; decide
  change (SlotEnsemble.rows (assembly ctx) hs env)[58]? = some calls at located
  rw [← cells, List.getElem?_map, List.getElem?_eq_getElem inside] at located
  cases Option.some.inj located
  apply Witness.sound (w := ⟨w.hints, w.events, w.target, rows⟩)
  simp only [Witness.check, checkExecution, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  exact ⟨⟨obs, head.trans header⟩, native, tape⟩

/-- Encode the original witness into fixed capacities; the validity equivalence
below requires that the native arrays fit without truncation. -/
def Witness.toSlots {c : BootClaim} (w : Witness c) (caps : Vector Nat 130)
    (_fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints w.target) caps)) : SlotWitness c caps :=
  let hs := capacities (context c w.hints w.target) caps
  ⟨w.hints, w.events, w.target, ⟨SlotEnsemble.assignment w.rows hs, SlotEnsemble.assignment_size w.rows hs⟩⟩

/-- Honest packing preserves both directions of the native boot checker. -/
theorem Witness.toSlots_iff {c : BootClaim} (w : Witness c) (caps : Vector Nat 130)
    (fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints w.target) caps)) :
    (w.toSlots caps fit).Accepted ↔ w.check = true := by
  let ctx := context c w.hints w.target
  let hs := capacities ctx caps
  obtain ⟨header, cells, _⟩ := SlotEnsemble.opens_assignment w.rows hs fit
  have ok := SlotEnsemble.accepts_assignment_iff w.rows (lookupFree ctx) hs fit
  have inside : 58 < w.rows.tables.length := by rw [← w.rows.same_length, table_count]; decide
  simp only [Witness.toSlots, SlotWitness.Accepted, SlotWitness.AcceptedUsing]
  rw [header, cells, ok, List.getElem?_map, List.getElem?_eq_getElem inside]
  simp only [Option.map_some, Option.some.injEq, exists_eq_left', Witness.check, checkExecution, Bool.and_eq_true,
    decide_eq_true_eq, ProvableType.toElements_inj_iff, description]
  tauto

/-- Execute the public claim and construct its padded field assignment. A budget
that cannot hold the generated native rows is rejected before packing. -/
def compileSlots? (c : BootClaim) (caps : Vector Nat 130) (hints : List Bytes) : Option (SlotWitness c caps) :=
  match compile? c hints with
  | none => none
  | some w => if fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints w.target) caps)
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
      exact (native.toSlots_iff caps fit).mpr (compile?_accepted source)
    next => contradiction

/-- A uniform public ceiling preserving every native table's intrinsic row-index
domain. Practical circuits can use tighter per-table bounds with `toSlots_iff`. -/
theorem language_iff_slots (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w : SlotWitness c (Vector.replicate 130 UInt64.size), w.Accepted := by
  constructor
  · intro execution
    obtain ⟨w, valid⟩ := (language_iff c budget).mp execution
    let caps := Vector.replicate 130 UInt64.size
    have fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints w.target) caps) := by
      rintro ⟨t, n⟩ mem
      have hn := (List.of_mem_zip mem).2
      have eqn : n = UInt64.size := by simpa [capacities, caps] using hn
      exact eqn ▸ t.length_le
    exact ⟨w.toSlots caps fit, (w.toSlots_iff caps fit).mpr valid⟩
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
