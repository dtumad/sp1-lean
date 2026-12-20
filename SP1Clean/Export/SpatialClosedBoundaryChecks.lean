module

public import SP1Clean.Export.SpatialWriteTape
public import SP1Clean.Export.InstalledFixedPreset
public import SP1Clean.Export.CheckedLedger
import ToClean.Air.Footprint

/-! # Closed host and Memory assertions on the cumulative spatial verifier

The host checker installs two zero assertions. The outgoing Memory checker emits changed
locations on its data channel and installs no assertions on its fresh check channel.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine FormalModel.Shard Soundness WriteObservationAssembly WriteSourceRegistry WriteProbe

private abbrev hostCheck (ctx : InstalledAssembly.Context) := Soundness.HostHintQueueBoundary.boundary ctx.source ctx.rebasedHintQueue ctx.target.host
private abbrev memoryCheck (ctx : InstalledAssembly.Context) := FinalMemoryChangeBoundary.closed (p := SP1Prime) ctx.source.sail.memorySnapshot ctx.target.sail.memorySnapshot
private abbrev hostBase (ctx : InstalledAssembly.Context) : Ensemble SP1Field SP1PublicIO :=
  let reg := HostFinalMemory.source_registration (p := SP1Prime) ctx.image ctx.source ctx.target.sail.memorySnapshot
  HostHintReadLocal.ensemble ctx.image ctx.source _ _ _ (HostFinalMemory.source_unique_names ctx.image ctx.source ctx.target.sail.memorySnapshot) reg.unique reg.tables
private abbrev memoryBase (ctx : InstalledAssembly.Context) : Ensemble SP1Field SP1PublicIO :=
  HostFinalMemory.withReceipts ctx.image ctx.source ctx.target.sail.memorySnapshot ctx.rebasedHintQueue ctx.target.host _ _ _
    (HostFinalMemory.source_unique_names ctx.image ctx.source ctx.target.sail.memorySnapshot)
    (HostFinalMemory.source_registration ctx.image ctx.source ctx.target.sail.memorySnapshot)

/-- Dedicated assertion channels installed by the two closed verifier circuits. -/
inductive ClosedBoundaryCheck where
  | host | memory

/-- Each closed circuit installs its own fresh assertion channel. -/
def ClosedBoundaryCheck.channel (ctx : InstalledAssembly.Context) : ClosedBoundaryCheck → RawChannel SP1Field
  | .host => (hostCheck ctx).channel (hostBase ctx)
  | .memory => (memoryCheck ctx).channel (memoryBase ctx)

/-- Actual registration in the full physical registry. -/
@[expose] def ClosedBoundaryCheck.index : ClosedBoundaryCheck → Fin 62
  | .host => 56
  | .memory => 57

/-- The two private assertion channels occupy these exact physical positions. -/
theorem ClosedBoundaryCheck.registry (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck) :
    (withCumulativeResources ctx).channels[k.index.val]? = some (k.channel ctx) := by cases k <;> rfl

/-- Number of physical signed occurrences, counting both sides of each zero assertion. -/
@[expose] def ClosedBoundaryCheck.sites : ClosedBoundaryCheck → Nat
  | .host => 4
  | .memory => 0

/-- The combined host assertion checks the incoming frontier and the terminal status.
All changed locations are emitted through the outgoing Memory data protocol. -/
@[expose] def ClosedBoundaryCheck.Spec (ctx : InstalledAssembly.Context) : ClosedBoundaryCheck → Prop
  | .host => ctx.source.host.io.hints.length < 2 ^ 48 ∧ (ctx.source.host.exitCode = none ∨ ctx.source.host.exitCode = ctx.target.host.exitCode)
  | .memory => True

private theorem original_registered (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck) :
    k.channel ctx ∈ (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
  cases k with
  | host => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  | memory => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- Both assertion protocols survive the observer and public statement installations. -/
theorem ClosedBoundaryCheck.native_registered (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck) :
    k.channel ctx ∈ (NativeShard.assembly ctx).channels :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (original_registered ctx k)))))

/-- Every original single-field assertion ledger is retained through the physical
spatial projection, fixed declaration table, statement checks and WRITE observer. -/
theorem supervisor_assertion_ledger (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))
    (ch : RawChannel SP1Field) (reg : ch ∈ (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels) (width : ch.arity = 1) :
    (supervisor (observed (hostObserver ctx w))).interactionsWith ch = w.interactionsWith ch := by
  have observerReg : ch ∈ (observer ctx).channels := List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ reg))
  have nativeReg : ch ∈ (NativeShard.assembly ctx).channels := List.mem_append_left _ (List.mem_append_left _ observerReg)
  have diff {other : RawChannel SP1Field} (n : other.arity ≠ 1) : ch ≠ other := fun eq => n (eq ▸ width)
  exact (prior_assertion_ledger _ _ reg width).trans
    ((observer_ledger ctx _ _ observerReg (diff (by decide))).trans (projectNative_ledger ctx w _ nativeReg (diff (by decide))))

private def Contract (xs : List (Interaction SP1Field)) (n : Nat) (meaning : Prop) : Prop :=
  xs.length = n ∧ (((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ meaning)

private theorem installed_contract (check : ClosedVerifier SP1Field) {ens : Ensemble SP1Field SP1PublicIO} {registered : check.circuit.channels ⊆ ens.channels}
    (w : EnsembleWitness (check.install ens registered)) {n : Nat} (count : 2 * check.operations.constraints.length = n)
    (small : n < SP1Prime) :
    let xs := w.interactionsWith (check.channel ens)
    xs.length = n ∧ (((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ check.Checks w.data) := by
  dsimp only
  have size := (w.channelOccurrences_eq_length (check.channel ens)).symm.trans ((check.installed_channelOccurrences w).trans count)
  refine ⟨size, ⟨fun ⟨fit, paid⟩ => (check.check_balanced_iff w).mp (Balance.logUp.balancedInteractions_of_balanced _ fit paid), ?_⟩⟩
  intro checked
  have matched := (check.check_balanced_iff w).mpr checked
  have fit : (Balance.logUp (F := SP1Field)).fits (w.interactionsWith (check.channel ens)).length := by
    simpa only [Balance.logUp,decide_eq_true_eq,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n,size] using small
  refine ⟨fit,matched.logUp_of_isBool ?_⟩
  rw [check.installed_check_interactions]
  exact Verifier.checkZeros_isBool (check.channelName ens) check.operations.constraints (Environment.fromInput w.publicInput w.data)

private theorem host_checks (ctx : InstalledAssembly.Context) (data : ProverData SP1Field) :
    (hostCheck ctx).Checks data ↔ ClosedBoundaryCheck.host.Spec ctx := by
  simp only [hostCheck,Soundness.HostHintQueueBoundary.boundary,ClosedVerifier.Checks,ClosedVerifier.operations,
    HostBoundary.closed_main,HostBoundary.main,circuit_norm,SP1Clean.HostHintQueueBoundary.circuit,
    SP1Clean.HostHintQueueBoundary.main,HostCommitEndpoint.circuit,HostCommitEndpoint.main,
    HostCommitBoundary.verifier,HostCommitBoundary.verifierMain,HostExitBoundary.circuit,
    HostExitBoundary.main,forall_eq_or_imp,Expression.eval,ite_eq_left_iff,one_ne_zero,imp_false,not_not,ClosedBoundaryCheck.Spec]

private theorem host_count (ctx : InstalledAssembly.Context) : 2 * (hostCheck ctx).operations.constraints.length = 4 := by
  simp only [hostCheck,Soundness.HostHintQueueBoundary.boundary, ClosedVerifier.operations, HostBoundary.closed_main,
    HostBoundary.main,circuit_norm,SP1Clean.HostHintQueueBoundary.circuit,SP1Clean.HostHintQueueBoundary.main,
    HostCommitEndpoint.circuit,HostCommitEndpoint.main,HostCommitBoundary.verifier,HostCommitBoundary.verifierMain,
    HostExitBoundary.circuit,HostExitBoundary.main]
  rfl

private theorem memory_constraints (ctx : InstalledAssembly.Context) : (memoryCheck ctx).operations.constraints = [] := by
  simp only [memoryCheck,ClosedVerifier.operations,FinalMemoryChangeBoundary.closed,FinalMemoryChangeBoundary.circuit,
    FinalMemoryChangeBoundary.raw_constraints]

private theorem supervisor_contract (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck)
    (w : EnsembleWitness (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue)) :
    let xs := w.interactionsWith (k.channel ctx)
    xs.length = k.sites ∧ (((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ k.Spec ctx) := by
  let m := HostObserved.baseWitness w
  let b := HostFinalMemory.baseWitness m
  let ch := k.channel ctx
  have width : ch.arity = 1 := by cases k <;> rfl
  have ne {other : RawChannel SP1Field} (wider : other.arity ≠ 1) : ch ≠ other := fun eq => wider (eq ▸ width)
  have mReg : ch ∈ (HostFinalMemory.Installed ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
    cases k with
    | host => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    | memory => exact List.mem_append_right _ (List.mem_singleton_self _)
  have obs := HostObserved.baseWitness_interactions w ch mReg (ne (by decide)) (ne (by decide))
  change (w.interactionsWith ch).length = k.sites ∧ (((Balance.logUp (F := SP1Field)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch)) ↔ k.Spec ctx)
  apply (congrArg (fun xs => Contract xs k.sites (k.Spec ctx)) obs).mp
  cases k with
  | host =>
    have bReg := HostHintQueueBoundary.assertionChannel_registered b
    have fm := HostFinalMemory.baseWitness_silent_interactions m ch bReg (ne (by decide)) (ne (by decide)) (ne (by decide))
    have padding := HaltPadding.interactions b ch
    apply (congrArg (fun xs => Contract xs 4 (ClosedBoundaryCheck.host.Spec ctx)) (padding.trans fm)).mp
    have result := installed_contract (hostCheck ctx) (Soundness.HostHintQueueBoundary.underlying b) (host_count ctx) (by decide)
    exact ⟨result.1,result.2.trans (host_checks ctx _)⟩
  | memory =>
    have size := memory_constraints ctx
    have empty : (m.interactionsWith ch).length = 0 :=
      (m.channelOccurrences_eq_length ch).symm.trans ((ClosedVerifier.installed_channelOccurrences (memoryCheck ctx) m).trans (by rw [size]; rfl))
    apply (congrArg (fun xs => Contract xs 0 True) (List.length_eq_zero_iff.mp empty).symm).mp
    exact ⟨rfl,⟨fun _ => trivial,fun _ => ⟨by decide,fun _ => rfl⟩⟩⟩

/-- On any physical witness these signed ledgers fit and balance exactly when their installed contracts hold. -/
theorem ClosedBoundaryCheck.ledger_iff (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck)
    (w : EnsembleWitness (withCumulativeResources ctx)) :
    let xs := w.interactionsWith (k.channel ctx)
    xs.length = k.sites ∧ (((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ k.Spec ctx) := by
  dsimp only
  rw [← supervisor_assertion_ledger ctx w (k.channel ctx) (original_registered ctx k) (by cases k <;> rfl)]
  exact supervisor_contract ctx k _

/-- A source admitted under a 48-bit live-hint ceiling fits the incoming queue encoding.
Any already-stopped release execution preserves its exit status. -/
theorem ClosedBoundaryCheck.canonical_spec (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck) {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (hints : ctx.limits.liveHints < 2 ^ 48) : k.Spec ctx := by
  cases k with
  | memory => trivial
  | host =>
    have incoming := execution.1.1.2.2.2.1 .liveHints
    refine ⟨incoming.trans_lt hints, ?_⟩
    by_cases running : ctx.source.host.exitCode = none
    · exact .inl running
    · exact .inr (congrArg (fun s : ExecutionState => s.host.exitCode) (execution.1.1.1.2.of_halted running).2.symm)

/-- A local release execution under the installed preset establishes the closed assertions
on every witness, independently of its public header or table values. -/
theorem ClosedBoundaryCheck.funded (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck) {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (w : EnsembleWitness (withCumulativeResources ctx)) :
    CheckedLedger (w.interactionsWith (k.channel ctx)) k.sites := by
  have result := k.ledger_iff ctx w
  have native := InstalledAssembly.nativeBounds preset
  have room : ctx.limits.liveHints ≤ SP1Prime - 1 := native.2.2.2.2.2.1
  have meaning := k.canonical_spec ctx execution (room.trans_lt (by decide))
  obtain ⟨fit,paid⟩ := result.2.mpr meaning
  exact ⟨result.1,paid,fit,Balance.logUp.balancedInteractions_of_balanced _ fit paid⟩

end SP1Clean.Export.NativeShard.SpatialReads
