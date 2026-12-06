import SP1Clean.Export.NativeShardRealization
import SP1Clean.FormalModel.BootClaim
import ToClean.Air.PhysicalAssignment

/-! # Compiling a boot-to-halt claim from private hints

The native compiler obtains its endpoints and event tape from execution. Its physical
assembly includes privately determined tables and heights. This is an executable
witness relation for a future proof backend.
-/

namespace SP1Clean.Export.BootExecution

open Air.Flat Semantics Machine FormalModel FormalModel.Shard
open NativeShard.SpatialReads.Payload
attribute [local irreducible] assembly

/-- Instantiate the local native assembly at the claimed boot and submitted final boundary. -/
def context (c : BootClaim) (hints : List Bytes) (target : ExecutionSnapshot) : InstalledAssembly.Context :=
  ⟨c.image, c.boot hints, target, c.commitments, c.limits⟩

/-- All data needed by the native checker beyond the public claim. -/
structure Witness (c : BootClaim) : Type 1 where
  /-- The private suffix of the boot queue. -/
  hints : List Bytes
  /-- Exact ordinary and syscall labels in retirement order. -/
  events : List ExecutionEvent
  /-- The complete outgoing Sail, host and clock state. -/
  target : ExecutionSnapshot
  /-- The native AIR witness for these particular boundaries. -/
  rows : EnsembleWitness (assembly (context c hints target))

/-- Check an arbitrary submitted witness, including its actual public header. -/
def Witness.check {c : BootClaim} (w : Witness c) : Bool :=
  let ctx := context c w.hints w.target
  c.observes w.target.host w.events &&
    decide (ProvableType.toElements w.rows.publicInput = ProvableType.toElements ctx.header) &&
    checkExecution ctx w.rows w.events

/-- Execute the guest and construct all native rows from its external inputs. -/
def compile? (c : BootClaim) (hints : List Bytes) : Option (Witness c) :=
  match c.run? hints with
  | none => none
  | some (events, target) =>
    if c.observes target.host events then
      let ctx := context c hints target
      (checkedCompiler ctx ctx.header events).map fun rows => ⟨hints, events, target, rows⟩
    else none

private theorem compiled_iff (ctx : InstalledAssembly.Context) (events : List ExecutionEvent)
    (budget : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    (checkedCompiler ctx ctx.header events).isSome = true ↔
      ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events := by
  rw [Option.isSome_iff_exists]
  exact ((compilerTarget ctx budget).succeeds_iff ctx.header events).trans
    (Soundness.Shard.interpretation_iff.trans (and_iff_right rfl))

/-- All target-dependent semantic checks respect equality of the complete realized endpoints. -/
private theorem retarget {c : BootClaim} {hints : List Bytes} {t u : ExecutionSnapshot} {events : List ExecutionEvent}
    (same : t.realize = u.realize)
    (run : ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) t events) :
    ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) u events := by
  have clock : t.clock = u.clock := congrArg ExecutionState.clock same
  have regs := ((SailSnapshot.realize_eq_iff ..).mp (congrArg ExecutionState.sail same)).1
  have pc : t.pc = u.pc := by simp only [ExecutionSnapshot.pc, regs]
  unfold ReleaseStatementExecution ReleaseAdmissibleExecution AdmissibleExecution Executes nativeProfile at *
  simpa only [same, clock, pc] using run

/-- Completeness quantifies over arbitrary semantic endpoints, including all representations
of sparse RAM. The caller provides the public preset bound only. -/
theorem compile?_isSome_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hints : List Bytes) : (compile? c hints).isSome = true ↔ c.Executes hints := by
  have result : (compile? c hints).isSome = true ↔
      ∃ events target, c.run? hints = some (events, target) ∧ c.observes target.host events = true ∧
        (checkedCompiler (context c hints target) (context c hints target).header events).isSome = true := by
    cases found : c.run? hints with
    | none => simp [compile?, found]
    | some pair =>
      obtain ⟨events, target⟩ := pair
      cases obs : c.observes target.host events <;> simp [compile?, found, obs]
  rw [result]
  constructor
  · rintro ⟨events, target, _, obs, compiled⟩
    exact ⟨target, events, (compiled_iff _ events budget).mp compiled, obs⟩
  · rintro ⟨target, events, run, obs⟩
    obtain ⟨last, replay, same⟩ := TraceGen.SparseTape.of_admissible run.1.1
    have host : last.host = target.host := congrArg ExecutionState.host same
    have halted := BootClaim.observes_halted obs
    have found : c.run? hints = some (events, last) :=
      (ExecutionSnapshot.runToHalt?_eq_some_iff ..).mpr ⟨run.1.1.work.1, host ▸ halted, replay⟩
    exact ⟨events, last, found, host ▸ obs, (compiled_iff _ events budget).mpr (retarget same.symm run)⟩

/-- Acceptance of arbitrary physical rows implies the claim for the supplied hints. -/
theorem Witness.sound {c : BootClaim} (w : Witness c) (checked : w.check = true) : c.Executes w.hints := by
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff] at checked
  obtain ⟨⟨obs, head⟩, checks⟩ := checked
  let ctx := context c w.hints w.target
  obtain ⟨fit, constraints, balanced, path⟩ := (checkExecution_iff ctx w.rows w.events).mp checks
  obtain ⟨_, facts, run⟩ := soundness ctx (heights := w.rows.heights)
    ⟨fit, w.rows, head, rfl, constraints, balanced⟩
  have same := (facts.executes.2.deterministic_of_final_clock path rfl).1
  exact ⟨w.target, w.events, same ▸ run, obs⟩

/-- Every compiled witness is accepted by the same checker available for arbitrary rows. -/
theorem compile?_accepted {c : BootClaim} {hints : List Bytes} {w : Witness c}
    (built : compile? c hints = some w) : w.check = true := by
  unfold compile? at built
  split at built
  next => contradiction
  next events target _ =>
    split at built
    next obs =>
      obtain ⟨rows, made, rfl⟩ := Option.map_eq_some_iff.mp built
      unfold checkedCompiler at made
      obtain ⟨_, _, test⟩ := Option.bind_eq_some_iff.mp made
      split at test
      next ok =>
        cases Option.some.inj test
        simp [Witness.check, obs, ok]
      next => contradiction
    next => contradiction

/-- Existentially hiding all trace and row data gives exactly the public language. -/
theorem language_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w : Witness c, w.check = true := by
  constructor
  · rintro ⟨hints, run⟩
    obtain ⟨w, built⟩ := Option.isSome_iff_exists.mp ((compile?_isSome_iff c budget hints).mpr run)
    exact ⟨w, compile?_accepted built⟩
  · rintro ⟨w, ok⟩
    exact ⟨w.hints, w.sound ok⟩

/-- The arithmetic assertions read the submitted physical cells. Every message and signed
weight is wired to its source expression at the declared table height. The typed witness
authenticates fixed columns and installation. -/
def Witness.arithmetic {c : BootClaim} (w : Witness c) : Prop :=
  let ctx := context c w.hints w.target
  let calls := w.rows.tables[58]'(by rw [← w.rows.same_length, table_count]; decide)
  c.observes w.target.host w.events = true ∧ w.rows.publicInput = ctx.header ∧
    EnsembleWiring.Holds (description ctx) w.rows ∧
    EventTape.check ctx.source.clock ctx.target.clock (NativeShard.SpatialReads.callsOfRows calls.table) w.events = true

/-- On these same cells, row and channel assertions recover native acceptance in both directions. -/
theorem Witness.check_iff_arithmetic {c : BootClaim} (w : Witness c) : w.check = true ↔ w.arithmetic := by
  simp only [Witness.check, Witness.arithmetic, checkExecution, Bool.and_eq_true,
    decide_eq_true_eq, ProvableType.toElements_inj_iff, EnsembleWiring.checkWitness_iff, and_assoc]

/-- Bounded semantic execution is equivalent to arithmetic obligations on some native witness. -/
theorem language_iff_arithmetic (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w : Witness c, w.arithmetic :=
  (language_iff c budget).trans (exists_congr fun w => w.check_iff_arithmetic)

/-- An untyped submission. The public claim determines the boot image and observations.
The native installation still depends on the private hints and the final snapshot. -/
structure PhysicalWitness (c : BootClaim) where
  /-- Private queue suffix at canonical boot. -/
  hints : List Bytes
  /-- Retired instructions and calls in execution order. -/
  events : List ExecutionEvent
  /-- Submitted final Sail, host and clock snapshot. -/
  target : ExecutionSnapshot
  /-- Physical height of each component in registry order. -/
  heights : Vector Nat (assembly (context c hints target)).tables.length
  /-- Unchecked physical cells grouped by table and row. -/
  tables : List (List (Array (ZMod SP1Prime)))

/-- Fixed-cell, lookup, row and signed-channel assertions start from these raw arrays.
The event check reads its syscall table from the same submission. -/
def PhysicalWitness.Accepted {c : BootClaim} (raw : PhysicalWitness c) : Prop :=
  let ctx := context c raw.hints raw.target
  c.observes raw.target.host raw.events = true ∧
    EnsembleWiring.AcceptsArrays (description ctx) raw.heights ctx.header raw.tables ∧
    ∃ calls, raw.tables[58]? = some calls ∧
      EventTape.check ctx.source.clock ctx.target.clock (NativeShard.SpatialReads.callsOfRows calls) raw.events = true

/-- Raw arithmetic acceptance reconstructs exactly the submitted cells as a native
witness that passes the original checker. -/
theorem PhysicalWitness.accepted_iff {c : BootClaim} (raw : PhysicalWitness c) :
    raw.Accepted ↔ ∃ rows : EnsembleWitness (assembly (context c raw.hints raw.target)),
      rows.publicInput = (context c raw.hints raw.target).header ∧
      rows.tables.map Table.table = raw.tables ∧ EnsembleWiring.heights rows = raw.heights ∧
      (Witness.mk raw.hints raw.events raw.target rows).check = true := by
  let ctx := context c raw.hints raw.target
  have slot (rows : EnsembleWitness (assembly ctx)) : 58 < rows.tables.length := by
    rw [← rows.same_length, table_count]
    decide
  have callRows (rows : EnsembleWitness (assembly ctx)) (same : rows.tables.map Table.table = raw.tables) :
      raw.tables[58]? = some (rows.tables[58]'(slot rows)).table := by
    rw [← same, List.getElem?_map, List.getElem?_eq_getElem (slot rows)]
    rfl
  simp only [PhysicalWitness.Accepted, EnsembleWiring.acceptsArrays_iff, Witness.check, checkExecution,
    Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  constructor
  · rintro ⟨obs, ⟨rows, built, shape, checked⟩, calls, same, tape⟩
    obtain ⟨header, cells⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    rw [callRows rows cells] at same
    cases Option.some.inj same
    exact ⟨rows, header, cells, shape, ⟨obs, header⟩, checked, tape⟩
  · rintro ⟨rows, header, cells, shape, ⟨obs, _⟩, checked, tape⟩
    exact ⟨obs, ⟨rows, (WitnessGeneration.assembleCells?_eq_some_iff ..).mpr ⟨header, cells⟩, shape, checked⟩,
      _, callRows rows cells, tape⟩

/-- A bounded boot claim has its Sail/PolyFun execution exactly when some untyped
physical submission satisfies the arithmetic predicates and public observations. -/
theorem language_iff_physical (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ raw : PhysicalWitness c, raw.Accepted := by
  rw [language_iff c budget]
  constructor
  · rintro ⟨w, ok⟩
    let raw : PhysicalWitness c := ⟨w.hints, w.events, w.target, EnsembleWiring.heights w.rows, w.rows.tables.map Table.table⟩
    have header : w.rows.publicInput = (context c w.hints w.target).header := by
      simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff] at ok
      exact ok.1.2
    exact ⟨raw, raw.accepted_iff.mpr ⟨w.rows, header, rfl, rfl, ok⟩⟩
  · rintro ⟨raw, accepted⟩
    obtain ⟨rows, _, _, _, checked⟩ := raw.accepted_iff.mp accepted
    exact ⟨⟨raw.hints, raw.events, raw.target, rows⟩, checked⟩

end SP1Clean.Export.BootExecution
