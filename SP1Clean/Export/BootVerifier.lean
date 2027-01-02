module

public import SP1Clean.Export.BootQueueTerminal
public import SP1Clean.Export.BootRegistry
import SP1Clean.Export.BootWriteTerminal
-- The equivalence below expands the implementations of the four installed checks.
import all SP1Clean.Export.SpatialExecutionBoundaryChecks
import all SP1Clean.Export.SpatialClosedBoundaryChecks
import all SP1Clean.Export.SpatialStreamCheck
import all SP1Clean.Export.SpatialPublicChecks

/-! # The boot verifier with variable endpoints

Clean's verifier emits interactions only, including a pair of interactions for each
zero check. Its assertion channels can be allocated using the public boot image alone.
We separate their payloads from the one variable-length part of the verifier, the
changed-location pulls. Specializing the payloads recovers the original ordered list
even on rejected endpoints. In particular the four guards are retained.
-/

public section

open Clean

namespace SP1Clean.Export.BootVerifier
open Air.Flat Circuit Semantics FormalModel Soundness NativeShard.SpatialReads

private abbrev header : Var SP1PublicIO SP1Field := varFromOffset SP1PublicIO 0
private abbrev finish (t : ExecutionSnapshot) :=
  SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) t.host.io.hints

/-! ## Fresh names depend only on the names already registered -/

private structure Names where
  source : String
  host : String
  sail : String
  streams : String
  declarations : String
  limits : String

private def names (ctx : InstalledAssembly.Context) : Names where
  source := (ExecutionBoundaryCheck.source.channel ctx).name
  host := (ClosedBoundaryCheck.host.channel ctx).name
  sail := (ExecutionBoundaryCheck.sail.channel ctx).name
  streams := (streamCheck ctx).name
  declarations := (StatementCheck.commitment.channel ctx).name
  limits := (StatementCheck.resources.channel ctx).name

private theorem names_eq (x y : InstalledAssembly.Context) (image : x.image = y.image) :
    names x = names y := by
  have atSlot {i : Nat} {a b : RawChannel SP1Field}
      (ha : (withCumulativeResources x).channels[i]? = some a)
      (hb : (withCumulativeResources y).channels[i]? = some b) : a.name = b.name := by
    have same := congrArg (fun ns : List String => ns[i]?)
      (BootExecution.Registry.cumulative_channel_names x y image)
    simpa only [List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] using same
  -- The memory check has no zero assertions.
  have mk (a b : Names) (src : a.source = b.source) (bank : a.host = b.host)
      (pc : a.sail = b.sail) (out : a.streams = b.streams)
      (pub : a.declarations = b.declarations) (res : a.limits = b.limits) : a = b := by
    cases a
    cases b
    exact Names.mk.injEq .. |>.mpr ⟨src, bank, pc, out, pub, res⟩
  refine mk _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact atSlot (ExecutionBoundaryCheck.source.registry x) (ExecutionBoundaryCheck.source.registry y)
  · exact atSlot (ClosedBoundaryCheck.host.registry x) (ClosedBoundaryCheck.host.registry y)
  · exact atSlot (ExecutionBoundaryCheck.sail.registry x) (ExecutionBoundaryCheck.sail.registry y)
  · exact atSlot (streamCheck_registered x) (streamCheck_registered y)
  · exact atSlot (StatementCheck.commitment.registry x) (StatementCheck.commitment.registry y)
  · exact atSlot (StatementCheck.resources.registry x) (StatementCheck.resources.registry y)

/-! ## Variable payloads -/

/-- Endpoint expressions shared between the verifier and the terminal tables. The
clock halves are reused by both the Sail and resource checks. -/
structure Terms where
  /-- Queue counters shared by the host boundary and the terminal seal. -/
  queue : Var BootQueueSeal.Counters SP1Field
  /-- Nonzero when the initial hint count exceeds the 48-bit queue limit. -/
  queueError : Expression SP1Field
  /-- Final digest words, selecting the deferred bank when the argument is true. -/
  bank : Bool → Var (ProvableVector Word 8) SP1Field
  /-- Enables the exit channel pull when the host recorded an exit. -/
  exited : Expression SP1Field
  /-- Host exit code, defaulting to zero when the pull is disabled. -/
  exitCode : Var Word SP1Field
  /-- Nonzero when the endpoint fails the static Sail boundary check. -/
  sailError : Expression SP1Field
  /-- Final clock divided by 2^24. -/
  clockHigh : Expression SP1Field
  /-- Low 24 bits of the final clock. -/
  clockLow : Expression SP1Field
  /-- The three limbs of the final PC compared with the public header. -/
  pc : fields 3 (Expression SP1Field)
  /-- Expected execution-shard flag in the public header. -/
  execution : Expression SP1Field
  /-- Final state pulled from the ordinary instruction observation channel. -/
  retirement : Var OrdinaryObservation.State SP1Field
  /-- Final cursor of the host write streams at the closing clock. -/
  cursor : Var WriteEffects.StreamCursor SP1Field
  /-- Nonzero when the host write streams fail their endpoint check. -/
  streamError : Expression SP1Field
  /-- Nonzero when execution exceeds the declared resource bounds. -/
  resourceError : Expression SP1Field

/-- The exact literals of the native installation, before using any acceptance facts. -/
@[expose] def literals (c : BootClaim) (hs : List Bytes) (t : ExecutionSnapshot) : Terms where
  queue := BootQueueSeal.literals (BootQueueSeal.encode c (c.publicInputs.hints ++ hs) t.host.io.hints)
  queueError := .const (if (c.publicInputs.hints ++ hs).length < 2 ^ 48 then 0 else 1)
  bank d := const (M := ProvableVector Word 8) (HostCommitEnsemble.sourceValues d t.host)
  exited := .const (if t.host.exitCode.isSome then 1 else 0)
  exitCode := const (HostExitBoundary.encode (t.host.exitCode.getD 0))
  sailError := .const (if SailBoundary.checkStatic (c.boot hs) t then 0 else 1)
  clockHigh := .const (t.clock / 2 ^ 24 : Nat)
  clockLow := .const (t.clock % 2 ^ 24 : Nat)
  pc := Vector.ofFn fun i : Fin 3 => .const ((Word.ofBitVec64 (p := SP1Prime) t.pc)[i.val])
  execution := .const (SailBoundary.executionShardFlag (c.boot hs) t)
  retirement := const (OrdinaryObservation.finalFor (c.boot hs).sail t.sail)
  cursor := const (WriteEffects.finalCursor t.clock (.fromEndpoints (c.boot hs).host t.host))
  streamError := .const (if WriteEffects.boundaryOK (c.boot hs).host t.host then 0 else 1)
  resourceError := .const (if ResourceBoundary.checkBounds c.limits (c.boot hs) t then 0 else 1)

/-- The only variable-length segment. Each changed location consumes one native key. -/
@[expose] def changes (c : BootClaim) (t : ExecutionSnapshot) : List (AbstractInteraction SP1Field) :=
  (((c.boot []).sail.memorySnapshot.changes t.sail.memorySnapshot).map
    (FinalMemoryChange.encode (p := SP1Prime))).map fun k =>
      (FinalMemoryChange.channel.pulled (const k)).toRaw

private def zeros (name : String) (xs : List (Expression SP1Field)) :=
  (Verifier.checkZeros name xs).circuitOperations.interactions

private def bank (c : BootClaim) (z : Terms) (d : Bool) : List (AbstractInteraction SP1Field) :=
  [((HostCommitChip.stateChannel d).pushed
      (const (HostCommitBoundary.start (HostCommitEnsemble.sourceValues d (c.boot []).host)))).toRaw,
   ((HostCommitChip.stateChannel d).pulled (HostCommitBoundary.final (z.bank d))).toRaw]

private def host (c : BootClaim) (z : Terms) : List (AbstractInteraction SP1Field) :=
  BootQueueSeal.boundary z.queue ++ bank c z false ++ bank c z true ++
    [(HostExitBoundary.channel.pulledIf z.exited z.exitCode).toRaw]

private def clockChecks (z : Terms) : List (Expression SP1Field) :=
  [header.final_clk_high - z.clockHigh, header.final_clk_low - z.clockLow]

private def prefixPorts (ns : Names) (c : BootClaim) (z : Terms)
    (memory : List (AbstractInteraction SP1Field)) : List (AbstractInteraction SP1Field) :=
  LocalCore.boundaryVerifier.circuitOperations.interactions ++
  zeros ns.source ((LocalSourceBoundary.checker c.image (c.boot [])).assertions header) ++
  (host c z ++ zeros ns.host [z.queueError, .const 0]) ++ memory ++
  zeros ns.sail (z.sailError :: clockChecks z ++
    [header.final_pc0 - z.pc[0], header.final_pc1 - z.pc[1], header.final_pc2 - z.pc[2],
      header.is_execution_shard - z.execution]) ++
  [(OrdinaryObservation.stateChannel.pushed
      (const (OrdinaryObservation.startFor (c.boot []).sail))).toRaw,
   (OrdinaryObservation.stateChannel.pulled z.retirement).toRaw]

private def ports (ns : Names) (c : BootClaim) (z : Terms)
    (memory : List (AbstractInteraction SP1Field)) : List (AbstractInteraction SP1Field) :=
  prefixPorts ns c z memory ++ BootWriteTerminal.verifier (WriteEffects.initialCursor 1) z.cursor ++
  zeros ns.streams [z.streamError] ++
  zeros ns.declarations ((CommitmentBoundary.checker c.commitments).assertions header) ++
  zeros ns.limits (z.resourceError :: clockChecks z)

/-- Allocate the verifier at the public boot image. The caller can splice the padded
changed-key ports at the same location as the literal native pulls. -/
def interactions (c : BootClaim) (z : Terms) (memory : List (AbstractInteraction SP1Field)) :=
  ports (names (BootExecution.context c [] (c.boot []))) c z memory

/-- Substituting endpoint expressions preserves every public position and channel. -/
theorem names_invariant (c : BootClaim) (a b : Terms) :
    (interactions c a []).map (·.channel.name) = (interactions c b []).map (·.channel.name) := by
  simp only [interactions, ports, prefixPorts, List.map_append]
  rfl

/-- The variable-length segment is invisible to every other channel.
No equality between the number of occupied edits and the padding is needed. -/
theorem filter_changes (c : BootClaim) (z : Terms) (t : ExecutionSnapshot) (name : String)
    (other : name ≠ (FinalMemoryChange.channel (p := SP1Prime)).name) :
    (interactions c z []).filter (·.channel.name == name) =
      (interactions c z (changes c t)).filter (·.channel.name == name) := by
  have empty : (changes c t).filter (·.channel.name == name) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    exact fun h => other (beq_iff_eq.mp h).symm
  simp only [interactions, ports, prefixPorts, List.filter_append, empty, List.filter_nil]

/-! ## Projection of the original verifier -/

private theorem raw_bind (a b : Verifier.Program SP1Field SP1PublicIO) :
    (a.andThen b).circuitOperations.interactions =
      a.circuitOperations.interactions ++ b.circuitOperations.interactions := by
  simp only [Verifier.Program.andThen, Verifier.Program.circuitOperations,
    Verifier.Program.operations, Verifier.operations_bind, Verifier.Operations.circuitOperations,
    Verifier.Operations.interactions, List.map_append, Operations.interactions_append]

private theorem raw_public (check : PublicVerifier SP1Field SP1PublicIO) (ens : Ensemble SP1Field SP1PublicIO) :
    (check.program ens).circuitOperations.interactions =
      zeros (check.channelName ens) (check.assertions header) := rfl

private theorem raw_closed (check : ClosedVerifier SP1Field) (ens : Ensemble SP1Field SP1PublicIO) :
    (check.program ens).circuitOperations.interactions =
      check.operations.interactions ++ zeros (check.channelName ens) check.operations.constraints := by
  simp only [ClosedVerifier.program, Verifier.Program.circuitOperations,
    Verifier.Program.operations, Verifier.operations_bind, Verifier.Operations.circuitOperations,
    Verifier.Operations.interactions, List.map_append, Operations.interactions_append]
  exact congrArg (· ++ zeros (check.channelName ens) check.operations.constraints) check.emit_interactions

private theorem raw_emit (check : ClosedVerifier SP1Field) :
    (check.interactionProgram (PublicIO := SP1PublicIO)).circuitOperations.interactions =
      check.operations.interactions := check.emit_interactions

variable (c : BootClaim) (hs : List Bytes) (t : ExecutionSnapshot)

private abbrev hostBoundary :=
  Soundness.HostHintQueueBoundary.boundary (c.boot hs) (finish t) t.host

private theorem host_ports :
    (hostBoundary c hs t).operations.interactions = host c (literals c hs t) := by
  have flag : ((c.boot hs).host.exitCode = none ∧ t.host.exitCode.isSome = true) ↔
      t.host.exitCode.isSome = true := and_iff_right rfl
  dsimp only [host, literals]
  rw [← BootQueueSeal.boundary_eq]
  simp only [hostBoundary, Soundness.HostHintQueueBoundary.boundary, ClosedVerifier.operations,
    HostBoundary.closed, HostBoundary.circuit, HostBoundary.main, SP1Clean.HostHintQueueBoundary.closed,
    SP1Clean.HostHintQueueBoundary.circuit, HostCommitEndpoint.circuit, HostCommitEndpoint.main,
    HostCommitBoundary.verifier, HostCommitBoundary.verifierMain, HostExitBoundary.circuit,
    HostExitBoundary.main, GeneralFormalCircuit.toSubcircuit_interactions, circuit_norm,
    flag]
  rfl

private theorem host_checks :
    (hostBoundary c hs t).operations.constraints = [(literals c hs t).queueError, .const 0] := by
  have allowed : (c.boot hs).host.exitCode = none ∨ (c.boot hs).host.exitCode = t.host.exitCode :=
    Or.inl rfl
  simp only [hostBoundary, Soundness.HostHintQueueBoundary.boundary, ClosedVerifier.operations,
    HostBoundary.closed, HostBoundary.circuit, HostBoundary.main, SP1Clean.HostHintQueueBoundary.circuit,
    SP1Clean.HostHintQueueBoundary.main, HostCommitEndpoint.circuit, HostCommitEndpoint.main,
    HostCommitBoundary.verifier, HostCommitBoundary.verifierMain, HostExitBoundary.circuit,
    HostExitBoundary.main, circuit_norm, ite_eq_left allowed]
  rfl

private theorem memory_ports (name : String) :
    let check := FinalMemoryChangeBoundary.closed (p := SP1Prime)
      (c.boot hs).sail.memorySnapshot t.sail.memorySnapshot
    check.operations.interactions ++ zeros name check.operations.constraints = changes c t := by
  have empty : zeros name [] = [] := rfl
  simp only [ClosedVerifier.operations, FinalMemoryChangeBoundary.closed,
    FinalMemoryChangeBoundary.circuit, FinalMemoryChangeBoundary.raw_interactions,
    FinalMemoryChangeBoundary.raw_constraints, empty, List.append_nil]
  rfl

private theorem supervisor_ports :
    (WriteSourceRegistry.base c.image (c.boot hs) t (finish t)).verifierOperations.interactions =
      prefixPorts (names (BootExecution.context c hs t)) c (literals c hs t) (changes c t) := by
  unfold Ensemble.verifierOperations
  simp only [WriteSourceRegistry.base, HostObserved.ensemble,
    HostObserved.producers, HostOrdinaryReceipts.ensemble, HostSailBoundary.ensemble,
    HostFinalMemory.ensemble, HostFinalMemory.withReceipts, HostFinalMemory.withRegisters,
    FinalReceiptEnsemble.install, Ensemble.replaceComponent, HostFinalMemory.base,
    Soundness.HostHintQueueBoundary.ensemble, HaltPadding.install, HostHintReadLocal.ensemble,
    HostLocalHandoff.ensemble, HostLocalCore.ensemble, PublicVerifier.install, ClosedVerifier.install,
    ClosedVerifier.withInteractions, HostLocalCore.baseEnsemble, raw_bind, raw_public, raw_closed,
    raw_emit]
  simp only [host_ports c hs t, host_checks c hs t, memory_ports c hs t]
  rfl

private theorem preprocessing_ports :
    (WriteObservationAssembly.preprocessing c.image (c.boot hs) t (finish t)).verifierOperations.interactions =
      prefixPorts (names (BootExecution.context c hs t)) c (literals c hs t) (changes c t) :=
  supervisor_ports c hs t

/-- The verifier has no direct constraints. The checks survive as pairs of interactions. -/
theorem constraints_eq :
    (Payload.assembly (BootExecution.context c hs t)).verifierOperations.constraints = [] := by
  have empty (xs : List (AbstractInteraction SP1Field)) :
      Operations.constraints (xs.map Operation.interact) = [] := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact empty (Payload.assembly (BootExecution.context c hs t)).verifier.operations.interactions

/-- Specialized expressions recover every native occurrence in order, on arbitrary
endpoints and hint suffixes. No opening or acceptance hypothesis is required. -/
theorem interactions_eq :
    (Payload.assembly (BootExecution.context c hs t)).verifierOperations.interactions =
      interactions c (literals c hs t) (changes c t) := by
  change (NativeShard.assembly (BootExecution.context c hs t)).verifier.circuitOperations.interactions = _
  rw [interactions, ← names_eq (BootExecution.context c hs t) (BootExecution.context c [] (c.boot [])) rfl]
  simp only [NativeShard.assembly, ResourceEnsemble.install, CommitmentEnsemble.install,
    CommitmentEnsemble.withSource, Clean.Air.Flat.Ensemble.appendTables, NativeShard.observer, WriteObservationAssembly.native,
    WriteObservationAssembly.assembly, WriteObservationAssembly.withCursors, PublicVerifier.install,
    ClosedVerifier.withInteractions, BootExecution.context, raw_bind, raw_public, raw_emit]
  rw [preprocessing_ports c hs t, BootWriteTerminal.verifier_eq]
  rfl

end SP1Clean.Export.BootVerifier
