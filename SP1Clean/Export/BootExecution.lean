import SP1Clean.Export.NativeShardRealization
import SP1Clean.FormalModel.BootTarget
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

/-- A generated witness for the installation reconstructed from a sparse endpoint opening. -/
structure OpenedWitness (c : BootClaim) : Type 1 where
  /-- Private suffix of the initial hint queue. -/
  hints : List Bytes
  /-- Retirement labels recovered by the boot interpreter. -/
  events : List ExecutionEvent
  /-- Sparse opening of the outgoing state. -/
  endpoint : BootClaim.TargetOpening
  /-- Native AIR rows generated for the reconstructed endpoint. -/
  rows : EnsembleWitness (assembly (context c hints (endpoint.snapshot c)))

/-- The native rows retain their original typed endpoint and event labels. -/
def OpenedWitness.native {c : BootClaim} (w : OpenedWitness c) : Witness c :=
  ⟨w.hints, w.events, w.endpoint.snapshot c, w.rows⟩

/-- Execute once, then generate the physical rows against the same reconstructed endpoint
that the raw verifier will use. Equal Sail memories can have different native sparse histories. -/
def compileTrace? (c : BootClaim) (hints : List Bytes) : Option (ExecutionSnapshot × OpenedWitness c) :=
  match c.run? hints with
  | none => none
  | some (events, target) =>
    if c.observes target.host events then
      let endpoint := BootClaim.TargetOpening.ofSnapshot c target
      let ctx := context c hints (endpoint.snapshot c)
      (checkedCompiler ctx ctx.header events).map fun rows => (target, ⟨hints, events, endpoint, rows⟩)
    else none

/-- Discard the interpreter's temporary snapshot. The submission contains only
the opening and the native physical rows generated from it. -/
def compileOpened? (c : BootClaim) (hints : List Bytes) : Option (OpenedWitness c) :=
  (compileTrace? c hints).map Prod.snd

/-- Compile the native AIR witness and its retirement labels from external inputs. -/
def compile? (c : BootClaim) (hints : List Bytes) : Option (Witness c) :=
  (compileOpened? c hints).map OpenedWitness.native

private theorem compiled_iff (ctx : InstalledAssembly.Context) (events : List ExecutionEvent)
    (budget : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    (checkedCompiler ctx ctx.header events).isSome = true ↔
      ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events := by
  rw [Option.isSome_iff_exists]
  exact ((realizes ctx budget).compiler.succeeds_iff ctx.header events).trans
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

/-- A semantic boot claim has exactly the tape and realized endpoint discovered by the
runner, even when its original endpoint used a different sparse representation of RAM. -/
theorem executes_iff_run (c : BootClaim) (hints : List Bytes) : c.Executes hints ↔
    ∃ events target, c.run? hints = some (events,target) ∧
      ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) target events ∧
      c.observes target.host events = true := by
  constructor
  · rintro ⟨target,events,run,obs⟩
    obtain ⟨last,replay,same⟩ := TraceGen.SparseTape.of_admissible run.1.1
    have host : last.host = target.host := congrArg ExecutionState.host same
    refine ⟨events,last,(ExecutionSnapshot.runToHalt?_eq_some_iff ..).mpr
      ⟨run.1.1.work.1,host ▸ BootClaim.observes_halted obs,replay⟩,retarget same.symm run,host ▸ obs⟩
  · rintro ⟨events,target,_,run,obs⟩
    exact ⟨target,events,run,obs⟩

/-- Completeness quantifies over arbitrary semantic endpoints, including all representations
of sparse RAM. The caller provides the public preset bound only. -/
theorem compileOpened?_isSome_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hints : List Bytes) : (compileOpened? c hints).isSome = true ↔ c.Executes hints := by
  let opened := fun t => (BootClaim.TargetOpening.ofSnapshot c t).snapshot c
  have result : (compileOpened? c hints).isSome = true ↔
      ∃ events target, c.run? hints = some (events, target) ∧ c.observes target.host events = true ∧
        (checkedCompiler (context c hints (opened target)) (context c hints (opened target)).header events).isSome = true := by
    cases found : c.run? hints with
    | none => simp [compileOpened?, compileTrace?, found]
    | some pair =>
      obtain ⟨events, target⟩ := pair
      cases obs : c.observes target.host events <;> simp [compileOpened?, compileTrace?, opened, found, obs]
  rw [result]
  constructor
  · rintro ⟨events, target, _, obs, compiled⟩
    refine ⟨opened target, events, (compiled_iff _ events budget).mp compiled, ?_⟩
    exact (congrArg (fun h => c.observes h events) (BootClaim.TargetOpening.snapshot_host c target obs)).trans obs
  · intro exec
    obtain ⟨events,target,found,run,obs⟩ := (executes_iff_run c hints).mp exec
    have restored := BootClaim.TargetOpening.snapshot_realize c target run obs
    exact ⟨events,target,found,obs,(compiled_iff _ events budget).mpr (retarget restored.symm run)⟩

/-- The typed native witness compiler has the complete bounded boot domain. -/
theorem compile?_isSome_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hints : List Bytes) : (compile? c hints).isSome = true ↔ c.Executes hints := by
  simpa only [compile?, Option.isSome_map] using compileOpened?_isSome_iff c budget hints

/-- Acceptance recovers the release execution at the submitted endpoint and on the exact event tape. -/
theorem Witness.execution_of_check {c : BootClaim} (w : Witness c) (checked : w.check = true) :
    ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot w.hints) w.target w.events ∧
      c.observes w.target.host w.events = true := by
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff] at checked
  obtain ⟨⟨obs, head⟩, checks⟩ := checked
  let ctx := context c w.hints w.target
  obtain ⟨fit, constraints, balanced, path⟩ := (checkExecution_iff ctx w.rows w.events).mp checks
  obtain ⟨_, facts, run⟩ := soundness ctx (heights := w.rows.heights)
    ⟨fit, w.rows, head, rfl, constraints, balanced⟩
  have same := (facts.executes.2.deterministic_of_final_clock path rfl).1
  exact ⟨same ▸ run, obs⟩

/-- Acceptance of arbitrary physical rows implies the claim for the supplied hints. -/
theorem Witness.sound {c : BootClaim} (w : Witness c) (checked : w.check = true) : c.Executes w.hints :=
  ⟨w.target, w.events, w.execution_of_check checked⟩

/-- ECALL is the host-call source installed by the physical publisher registry. -/
def ecallPosition : Nat := WriteSourceRegistry.position (.host .ecall)

/-- Public observations and header equality are shared by all boot table selections. -/
def checkHeader (c : BootClaim) (hints : List Bytes) (target : ExecutionSnapshot)
    (rows : EnsembleWitness (assembly (context c hints target))) : Bool :=
  let ctx := context c hints target
  let ecall := rows.tables[ecallPosition]'(by rw [← rows.same_length,table_count]; decide)
  c.observesCalls target.host (NativeShard.SpatialReads.callsOfRows ecall.table) &&
    decide (ProvableType.toElements rows.publicInput = ProvableType.toElements ctx.header)

/-- Check the public observations and header plus the selected physical tables and channels. -/
def checkRowsSelected (c : BootClaim) (hints : List Bytes) (target : ExecutionSnapshot)
    (rows : EnsembleWitness (assembly (context c hints target))) (tables channels : String → Bool) : Bool :=
  checkHeader c hints target rows && (description (context c hints target)).checkSelected rows tables channels

/-- Check the public ECALL observations, header, all rows, and the selected native balances. -/
def checkRowsOn (c : BootClaim) (hints : List Bytes) (target : ExecutionSnapshot)
    (rows : EnsembleWitness (assembly (context c hints target))) (selected : String → Bool) : Bool :=
  checkHeader c hints target rows && (description (context c hints target)).checkWitnessOn rows selected

/-- Check the public boot observations and the entire native ensemble. -/
def checkRows (c : BootClaim) (hints : List Bytes) (target : ExecutionSnapshot)
    (rows : EnsembleWitness (assembly (context c hints target))) : Bool :=
  checkRowsOn c hints target rows (fun _ => true)

/-- Discharge one selected balance while retaining the public boot observations,
the full occurrence bounds and the native constraints. -/
theorem checkRowsOn_split (c : BootClaim) (hints : List Bytes) (target : ExecutionSnapshot)
    (rows : EnsembleWitness (assembly (context c hints target))) (selected : String → Bool)
    (ch : RawChannel (ZMod SP1Prime)) (registered : ch ∈ (assembly (context c hints target)).channels)
    (active : selected ch.name = true) :
    checkRowsOn c hints target rows selected = true ↔
      checkRowsOn c hints target rows (fun name => selected name && name != ch.name) = true ∧
        LogUpBalanced (rows.interactionsWith ch) := by
  let ctx := context c hints target
  simp only [checkRowsOn,Bool.and_eq_true]
  rw [(description ctx).checkWitnessOn_split rows selected ch registered active]
  simp only [ctx,and_assoc]

/-- The physical boot checker accepts exactly when these same rows pass the labeled checker
for some retirement tape. Both sides refer to the same private hints and complete target. -/
theorem checkRows_iff (c : BootClaim) (hs : List Bytes) (t : ExecutionSnapshot)
    (rows : EnsembleWitness (assembly (context c hs t))) :
    checkRows c hs t rows = true ↔ ∃ es, (Witness.mk hs es t rows).check = true := by
  let ctx := context c hs t
  let ecall := rows.tables[ecallPosition]'(by rw [← rows.same_length,table_count]; decide)
  let calls := NativeShard.SpatialReads.callsOfRows ecall.table
  have observe {es} (ok : EventTape.check ctx.source.clock ctx.target.clock calls es = true) :=
    c.observesCalls_perm t.host (EventTape.calls_perm ok)
  simp only [checkRows,checkRowsOn,checkHeader,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff]
  change (c.observesCalls t.host calls = true ∧ rows.publicInput = ctx.header) ∧
    (description ctx).checkWitness rows = true ↔ _
  constructor
  · rintro ⟨⟨obs,header⟩,raw⟩
    obtain ⟨fit,valid,balanced⟩ := (EnsembleCheck.checkWitness_iff ..).mp raw
    obtain ⟨es,facts,_⟩ := soundness ctx (heights := rows.heights) ⟨fit,rows,header,rfl,valid,balanced⟩
    have exactTape := (checkExecution_iff ctx rows es).mpr ⟨fit,valid,balanced,facts.executes.2⟩
    have projected : EventTape.check ctx.source.clock ctx.target.clock calls es = true := (Bool.and_eq_true_iff.mp exactTape).2
    refine ⟨es,?_⟩
    simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff]
    exact ⟨⟨(observe projected) ▸ obs,header⟩,exactTape⟩
  · rintro ⟨es,ok⟩
    simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff] at ok
    obtain ⟨raw,tape⟩ := Bool.and_eq_true_iff.mp ok.2
    exact ⟨⟨(observe tape).symm ▸ ok.1.1,ok.1.2⟩,raw⟩

/-- An accepted labeled witness passes the physical checker on its existing rows. -/
theorem Witness.checkRows_of_check {c : BootClaim} (w : Witness c) (ok : w.check = true) :
    checkRows c w.hints w.target w.rows = true := (checkRows_iff ..).mpr ⟨w.events,ok⟩

/-- The raw physical checker implies the public boot claim with these private hints. -/
theorem checkRows_sound {c : BootClaim} {hs : List Bytes} {t : ExecutionSnapshot}
    {rows : EnsembleWitness (assembly (context c hs t))} (ok : checkRows c hs t rows = true) : c.Executes hs := by
  obtain ⟨es,valid⟩ := (checkRows_iff ..).mp ok
  exact Witness.sound (Witness.mk hs es t rows) valid

/-- The original interpreter endpoint is available for packing without replaying
the guest. It is never supplied to the verifier. -/
theorem compileTrace?_source {c : BootClaim} {hs : List Bytes} {t : ExecutionSnapshot} {w : OpenedWitness c}
    (built : compileTrace? c hs = some (t, w)) :
    w.hints = hs ∧ c.run? hs = some (w.events, t) ∧ c.observes t.host w.events = true ∧
      w.endpoint = BootClaim.TargetOpening.ofSnapshot c t ∧
      checkedCompiler (context c w.hints w.native.target) (context c w.hints w.native.target).header w.events = some w.rows := by
  unfold compileTrace? at built
  split at built
  next => contradiction
  next events target run =>
    split at built
    next obs =>
      obtain ⟨rows, made, same⟩ := Option.map_eq_some_iff.mp built
      cases same
      exact ⟨rfl, run, obs, rfl, made⟩
    next => contradiction

/-- Recover the inputs and the exact checked rows of a successful compilation. -/
theorem compileOpened?_source {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (built : compileOpened? c hs = some w) :
    w.hints = hs ∧ (∃ t, c.run? hs = some (w.events, t) ∧ c.observes t.host w.events = true ∧
      w.endpoint = BootClaim.TargetOpening.ofSnapshot c t) ∧
    checkedCompiler (context c w.hints w.native.target) (context c w.hints w.native.target).header w.events = some w.rows := by
  obtain ⟨⟨t, native⟩, made, rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨suffix, run, obs, endpoint, rows⟩ := compileTrace?_source made
  exact ⟨suffix, ⟨t, run, obs, endpoint⟩, rows⟩

/-- Honest compilation gives a minimal RAM opening and checks the native witness
against the reconstructed endpoint and the public boot observations. -/
theorem compileOpened?_accepted {c : BootClaim} {hints : List Bytes} {w : OpenedWitness c}
    (built : compileOpened? c hints = some w) :
    c.image.memorySnapshot.minimalPatch w.endpoint.entries = true ∧ w.native.check = true := by
  obtain ⟨_, ⟨target, _, obs, endpoint⟩, made⟩ := compileOpened?_source built
  have host : w.native.target.host = target.host := by
    change (w.endpoint.snapshot c).host = target.host
    rw [endpoint]
    exact BootClaim.TargetOpening.snapshot_host c target obs
  unfold checkedCompiler at made
  obtain ⟨rows, _, test⟩ := Option.bind_eq_some_iff.mp made
  split at test
  next ok =>
    have same := Option.some.inj test
    subst rows
    refine ⟨by rw [endpoint]; exact BootClaim.TargetOpening.minimal c target, ?_⟩
    simp only [Witness.check, Bool.and_eq_true]
    exact ⟨⟨(congrArg (fun h => c.observes h w.events) host).trans obs, decide_eq_true ok.1⟩, ok.2⟩
  next => contradiction

/-- Every compiled native witness passes the arbitrary-row checker. -/
theorem compile?_accepted {c : BootClaim} {hints : List Bytes} {w : Witness c}
    (built : compile? c hints = some w) : w.check = true := by
  obtain ⟨_, made, rfl⟩ := Option.map_eq_some_iff.mp built
  exact (compileOpened?_accepted made).2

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
  let calls := w.rows.tables[ecallPosition]'(by rw [← w.rows.same_length, table_count]; decide)
  c.observes w.target.host w.events = true ∧ w.rows.publicInput = ctx.header ∧
    EnsembleWiring.Holds (description ctx) w.rows ∧
    EventTape.check ctx.source.clock ctx.target.clock (NativeShard.SpatialReads.callsOfRows calls.table) w.events = true

/-- On these same cells, row and channel assertions recover native acceptance in both directions. -/
theorem Witness.check_iff_arithmetic {c : BootClaim} (w : Witness c) : w.check = true ↔ w.arithmetic := by
  simp only [Witness.check, Witness.arithmetic, checkExecution, Bool.and_eq_true,
    decide_eq_true_eq, ProvableType.toElements_inj_iff, EnsembleWiring.checkWitness_iff, and_assoc]
  rfl

/-- Bounded semantic execution is equivalent to arithmetic obligations on some native witness. -/
theorem language_iff_arithmetic (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w : Witness c, w.arithmetic :=
  (language_iff c budget).trans (exists_congr fun w => w.check_iff_arithmetic)

/-- An untyped submission. The public claim determines the boot image and observations.
The native installation still depends on the private hints and the final snapshot. -/
structure PhysicalWitness (c : BootClaim) where
  /-- Private queue suffix at canonical boot. -/
  hints : List Bytes
  /-- Outgoing registers and private streams, with changed RAM words over the public image. -/
  endpoint : BootClaim.TargetOpening
  /-- Physical height of each component in registry order. -/
  heights : Vector Nat (assembly (context c hints (endpoint.snapshot c))).tables.length
  /-- Unchecked physical cells grouped by table and row. -/
  tables : List (List (Array (ZMod SP1Prime)))

/-- Reconstruct the target from the public claim and the private opening. -/
def PhysicalWitness.target {c : BootClaim} (raw : PhysicalWitness c) := raw.endpoint.snapshot c

/-- Fixed-cell, lookup, row and signed-channel assertions start from these raw arrays.
The verifier reads the declaration flags from these same ECALL cells. -/
def PhysicalWitness.Accepted {c : BootClaim} (raw : PhysicalWitness c) : Prop :=
  let ctx := context c raw.hints raw.target
  c.image.memorySnapshot.minimalPatch raw.endpoint.entries = true ∧
    EnsembleWiring.AcceptsArrays (description ctx) raw.heights ctx.header raw.tables ∧
    ∃ calls, raw.tables[ecallPosition]? = some calls ∧
      c.observesCalls raw.target.host (NativeShard.SpatialReads.callsOfRows calls) = true

/-- Read an arbitrary condition on the unique ECALL table back from raw cells. -/
theorem PhysicalWitness.recover_iff {c : BootClaim} (raw : PhysicalWitness c)
    (condition : List (Array (ZMod SP1Prime)) → Prop) :
    let ctx := context c raw.hints raw.target
    (EnsembleWiring.AcceptsArrays (description ctx) raw.heights ctx.header raw.tables ∧
      ∃ calls, raw.tables[ecallPosition]? = some calls ∧ condition calls) ↔
    ∃ rows : EnsembleWitness (assembly ctx), rows.publicInput = ctx.header ∧
      rows.tables.map Table.table = raw.tables ∧ EnsembleWiring.heights rows = raw.heights ∧
      (description ctx).checkWitness rows = true ∧
      condition (rows.tables[ecallPosition]'(by rw [← rows.same_length, table_count]; decide)).table := by
  intro ctx
  have slot (rows : EnsembleWitness (assembly ctx)) : ecallPosition < rows.tables.length := by
    rw [← rows.same_length, table_count]
    decide
  have callRows (rows : EnsembleWitness (assembly ctx)) (same : rows.tables.map Table.table = raw.tables) :
      raw.tables[ecallPosition]? = some (rows.tables[ecallPosition]'(slot rows)).table := by
    rw [← same, List.getElem?_map, List.getElem?_eq_getElem (slot rows)]
    rfl
  rw [EnsembleWiring.acceptsArrays_iff (description ctx) raw.heights ctx.header raw.tables]
  constructor
  · rintro ⟨⟨rows, built, shape, checked⟩, calls, same, obs⟩
    obtain ⟨header, cells⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    rw [callRows rows cells] at same
    cases Option.some.inj same
    exact ⟨rows, header, cells, shape, checked, obs⟩
  · rintro ⟨rows, header, cells, shape, checked, obs⟩
    exact ⟨⟨rows, (WitnessGeneration.assembleCells?_eq_some_iff ..).mpr ⟨header, cells⟩, shape, checked⟩,
      _, callRows rows cells, obs⟩

/-- Check the submitted cells and heights. Canonical RAM encoding is a separate policy. -/
def PhysicalWitness.check {c : BootClaim} (raw : PhysicalWitness c) : Bool :=
  let ctx := context c raw.hints raw.target
  decide (raw.tables.map List.length = raw.heights.toList) &&
    (WitnessGeneration.assembleCells? (assembly ctx) ctx.header raw.tables).any (checkRows c raw.hints raw.target)

theorem PhysicalWitness.check_iff {c : BootClaim} (raw : PhysicalWitness c) :
    raw.check = true ↔ ∃ rows : EnsembleWitness (assembly (context c raw.hints raw.target)),
      rows.publicInput = (context c raw.hints raw.target).header ∧
      rows.tables.map Table.table = raw.tables ∧ EnsembleWiring.heights rows = raw.heights ∧
      checkRows c raw.hints raw.target rows = true := by
  have lengths (rows : EnsembleWitness (assembly (context c raw.hints raw.target)))
      (cells : rows.tables.map Table.table = raw.tables) :
      raw.tables.map List.length = (EnsembleWiring.heights rows).toList := by
    simp only [← cells, EnsembleWiring.heights, EnsembleWitness.heights, Vector.toList_mk,
      List.map_map, Function.comp_def]
  simp only [PhysicalWitness.check, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true]
  constructor
  · rintro ⟨height, rows, built, checked⟩
    obtain ⟨header, cells⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    exact ⟨rows, header, cells, Vector.toList_inj.mp ((lengths rows cells).symm.trans height), checked⟩
  · rintro ⟨rows, header, cells, shape, checked⟩
    exact ⟨(lengths rows cells).trans (Vector.toList_inj.mpr shape), rows,
      (WitnessGeneration.assembleCells?_eq_some_iff ..).mpr ⟨header, cells⟩, checked⟩

/-- Raw arithmetic acceptance reconstructs exactly the submitted cells as a native
witness that passes the original checker. -/
theorem PhysicalWitness.accepted_iff {c : BootClaim} (raw : PhysicalWitness c) :
    raw.Accepted ↔ c.image.memorySnapshot.minimalPatch raw.endpoint.entries = true ∧ ∃ rows : EnsembleWitness (assembly (context c raw.hints raw.target)),
      rows.publicInput = (context c raw.hints raw.target).header ∧
      rows.tables.map Table.table = raw.tables ∧ EnsembleWiring.heights rows = raw.heights ∧
      checkRows c raw.hints raw.target rows = true := by
  apply and_congr_right
  intro _
  refine (raw.recover_iff (fun calls =>
    c.observesCalls raw.target.host (NativeShard.SpatialReads.callsOfRows calls) = true)).trans ?_
  simp only [checkRows, checkRowsOn, checkHeader, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  exact exists_congr fun _ => and_congr_right fun h => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨checked, obs⟩ => ⟨⟨obs, h⟩, checked⟩, fun ⟨⟨obs, _⟩, checked⟩ => ⟨checked, obs⟩⟩

/-- Submit the raw arrays from an honest compilation, omitting the complete RAM and event tape. -/
def OpenedWitness.physical {c : BootClaim} (w : OpenedWitness c) : PhysicalWitness c :=
  ⟨w.hints, w.endpoint, EnsembleWiring.heights w.rows, w.rows.tables.map Table.table⟩

/-- Successful compilation yields an accepted raw submission at this sparse endpoint. -/
theorem physical_accepted {c : BootClaim} {hints} {w : OpenedWitness c} (made : compileOpened? c hints = some w) :
    w.physical.Accepted := by
  obtain ⟨minimal, checked⟩ := compileOpened?_accepted made
  have valid := w.native.checkRows_of_check checked
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff] at checked
  exact w.physical.accepted_iff.mpr ⟨minimal, w.rows, checked.1.2, rfl, rfl, valid⟩

/-- A bounded boot claim has its Sail/PolyFun execution exactly when some untyped
physical submission satisfies the arithmetic predicates and public observations. -/
theorem language_iff_physical (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ raw : PhysicalWitness c, raw.Accepted := by
  constructor
  · rintro ⟨hints, run⟩
    obtain ⟨w, built⟩ := Option.isSome_iff_exists.mp ((compileOpened?_isSome_iff c budget hints).mpr run)
    exact ⟨w.physical, physical_accepted built⟩
  · rintro ⟨raw, accepted⟩
    obtain ⟨_, rows, _, _, _, checked⟩ := raw.accepted_iff.mp accepted
    exact ⟨raw.hints, checkRows_sound checked⟩

end SP1Clean.Export.BootExecution
