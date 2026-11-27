import SP1Clean.Export.SpatialPublicChecks
import SP1Clean.Export.SpatialWriteTape

/-! # The public source and Sail frame assertions on the complete spatial witness -/

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Machine FormalModel.Shard Soundness WriteObservationAssembly WriteSourceRegistry WriteProbe

private abbrev F := ZMod SP1Prime
private abbrev registry {ens : Ensemble F SP1PublicIO} (_ : EnsembleWitness ens) := ens.channels
private abbrev last (ctx : InstalledAssembly.Context) := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
private abbrev sourceCheck (ctx : InstalledAssembly.Context) := LocalSourceBoundary.checker (p := SP1Prime) ctx.image ctx.source
private abbrev sailCheck (ctx : InstalledAssembly.Context) := SailBoundary.checker (p := SP1Prime) ctx.source ctx.target
private abbrev memory (ctx : InstalledAssembly.Context) := HostFinalMemory.Installed (p := SP1Prime) ctx.image ctx.source ctx.target (last ctx)

private abbrev sourceBase (ctx : InstalledAssembly.Context) : Ensemble F SP1PublicIO :=
  let reg := HostFinalMemory.source_registration (p := SP1Prime) ctx.image ctx.source ctx.target.sail.memorySnapshot
  HostLocalCore.baseEnsemble ctx.image ctx.source _ _
    (HostFinalMemory.source_unique_names ctx.image ctx.source ctx.target.sail.memorySnapshot) reg.unique reg.tables

/-- The installed incoming execution assertion and the assertion on the complete Sail frame. -/
inductive ExecutionBoundaryCheck where
  | source | sail

/-- The verifier's original single-field channel for this boundary assertion. -/
def ExecutionBoundaryCheck.channel (ctx : InstalledAssembly.Context) : ExecutionBoundaryCheck → RawChannel F
  | .source => (sourceCheck ctx).channel (sourceBase ctx)
  | .sail => (sailCheck ctx).channel (memory ctx)

/-- Semantic contract checked on the witness's public input at this boundary. -/
def ExecutionBoundaryCheck.Spec (ctx : InstalledAssembly.Context) (input : SP1PublicIO F) : ExecutionBoundaryCheck → Prop
  | .source => LocalSourceBoundary.Spec ctx.image ctx.source input
  | .sail => SailBoundary.Spec ctx.source ctx.target input

/-- Position in the final 62-channel physical registry. -/
def ExecutionBoundaryCheck.index : ExecutionBoundaryCheck → Fin 62
  | .source => 55
  | .sail => 58

/-- The source and Sail assertions occupy their respective physical registry slots. -/
theorem ExecutionBoundaryCheck.registry (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) :
    (withCumulativeResources ctx).channels[k.index.val]? = some (k.channel ctx) := by cases k <;> rfl

private theorem original_registered (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) :
    k.channel ctx ∈ (base ctx.image ctx.source ctx.target (last ctx)).channels := by
  cases k with
  | sail => exact List.mem_append_right _ (List.mem_singleton_self _)
  | source => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))

private theorem observer_registered (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) :
    k.channel ctx ∈ (observer ctx).channels :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (original_registered ctx k)))

/-- Both original checkers remain registered through the declaration and statement installations. -/
theorem ExecutionBoundaryCheck.native_registered (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) :
    k.channel ctx ∈ (NativeShard.assembly ctx).channels := by
  exact List.mem_append_left _ (List.mem_append_left _ (observer_registered ctx k))

private abbrev supervisorOf (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :=
  supervisor (observed (hostObserver ctx w))

private theorem original_ledger (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck)
    (w : EnsembleWitness (withCumulativeResources ctx)) :
    (supervisorOf ctx w).interactionsWith (k.channel ctx) = w.interactionsWith (k.channel ctx) := by
  have width : (k.channel ctx).arity = 1 := by cases k <;> rfl
  have diff {other : RawChannel F} (n : other.arity ≠ 1) : k.channel ctx ≠ other := fun eq => n (eq ▸ width)
  exact (prior_assertion_ledger _ _ (original_registered ctx k) width).trans
    ((observer_ledger ctx _ _ (observer_registered ctx k) (diff (by decide))).trans
      (projectNative_ledger ctx w _ (k.native_registered ctx) (diff (by decide))))

private theorem supervisor_publicInput {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State F}
    (w : EnsembleWitness (WriteObservationAssembly.assembly image source target finish)) :
    (supervisor (observed w)).publicInput = w.publicInput := by
  let appended := WriteObservationAssembly.appended image source target finish
  have hdr : (observed w).publicInput = w.publicInput := rfl
  exact ((WriteSourceRegistry.sameRows ..).publicInput (appended.project (observed w))).trans ((appended.publicInput (observed w)).trans hdr)

private theorem supervisor_header (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    (supervisorOf ctx w).publicInput = w.publicInput := by
  let n := projectNative ctx w
  let check := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
  let resources := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
  have inner : (declarationsOf n).publicInput = n.publicInput :=
    (check.project_publicInput (resources.project n)).trans (resources.project_publicInput n)
  have old := projectObserver_header (ctx := ctx) (declarationsOf n)
  exact (supervisor_publicInput (hostObserver ctx w)).trans (old.trans (inner.trans (projectNative_header ctx w)))

private abbrev sailWitness (ctx : InstalledAssembly.Context)
    (w : EnsembleWitness (base ctx.image ctx.source ctx.target (last ctx))) :=
  HostOrdinaryReceipts.baseWitness (HostObserved.producerWitness w)

/-- The observer's producer and verifier preserve the original Sail assertion receipts. -/
private theorem sail_ledger (ctx : InstalledAssembly.Context)
    (w : EnsembleWitness (base ctx.image ctx.source ctx.target (last ctx))) :
    (sailWitness ctx w).interactionsWith (ExecutionBoundaryCheck.sail.channel ctx) =
      w.interactionsWith (ExecutionBoundaryCheck.sail.channel ctx) := by
  let ch := ExecutionBoundaryCheck.sail.channel ctx
  have different {other : RawChannel F} (n : other.arity ≠ 1) : ch ≠ other := fun eq => n (eq ▸ rfl)
  exact (HostOrdinaryReceipts.baseWitness_interactions (HostObserved.producerWitness w) ch (different (by decide))).trans
    (HostObserved.producerWitness_interactions w ch (different (by decide)))

private theorem source_ledger (ctx : InstalledAssembly.Context)
    (w : EnsembleWitness (base ctx.image ctx.source ctx.target (last ctx))) :
    (hostWitness w).interactionsWith (ExecutionBoundaryCheck.source.channel ctx) =
      w.interactionsWith (ExecutionBoundaryCheck.source.channel ctx) := by
  let ch := ExecutionBoundaryCheck.source.channel ctx
  let m := HostObserved.baseWitness w
  let b := HostFinalMemory.baseWitness m
  have different {other : RawChannel F} (n : other.arity ≠ 1) : ch ≠ other := fun eq => n (eq ▸ rfl)
  have reg : ch ∈ ((sourceCheck ctx).install (sourceBase ctx)).channels := List.mem_append_right _ (List.mem_singleton_self _)
  have boundaryReg : ch ∈ registry b := List.mem_append_left _ reg
  have memoryReg : ch ∈ (memory ctx).channels := List.mem_append_left _ boundaryReg
  have obs := HostObserved.baseWitness_interactions w ch memoryReg (different (by decide)) (different (by decide))
  have fm := HostFinalMemory.baseWitness_silent_interactions m ch boundaryReg (different (by decide)) (different (by decide)) (different (by decide))
  have quiet : ch ∉ (Soundness.HostHintQueueBoundary.boundary ctx.source (last ctx) ctx.target.host).circuit.channels := by
    have absent : 1 ∉ (Soundness.HostHintQueueBoundary.boundaryChannels (p := SP1Prime)).map RawChannel.arity := of_decide_eq_true rfl
    exact fun used => absent (List.mem_map_of_mem (f := RawChannel.arity) (Soundness.HostHintQueueBoundary.boundary_channels_subset _ _ _ used))
  exact (Soundness.HostHintQueueBoundary.projected_silent_interactions b ch reg quiet).trans (fm.trans obs)

/-- Number of physical zero-check occurrences: each assertion emits its own push and pull. -/
def ExecutionBoundaryCheck.sites : ExecutionBoundaryCheck → Nat
  | .source => 16
  | .sail => 14

private def Contract (xs : List (Interaction F)) (sites : Nat) (meaning : Prop) : Prop :=
  xs.length = sites ∧ (((Balance.logUp (F := F)).fits xs.length ∧ LogUpBalanced xs) ↔ meaning)

private theorem installed_contract (check : PublicVerifier F SP1PublicIO) {lower : Ensemble F SP1PublicIO}
    (w : EnsembleWitness (check.install lower)) {count : Nat} (size : 2 * (check.assertions (varFromOffset SP1PublicIO 0)).length = count)
    (bounded : check.CountBound) {spec : Prop} (meaning : check.Checks w.publicInput w.data ↔ spec) :
    Contract (w.interactionsWith (check.channel lower)) count spec :=
  ⟨(check.installed_check_length w).trans size,(check.own_ledger_iff w bounded).trans meaning⟩

private theorem source_contract (ctx : InstalledAssembly.Context) (w : EnsembleWitness (base ctx.image ctx.source ctx.target (last ctx))) :
    Contract (w.interactionsWith (ExecutionBoundaryCheck.source.channel ctx)) 16 (LocalSourceBoundary.Spec ctx.image ctx.source w.publicInput) := by
  let host := hostWitness w
  have head : host.publicInput = w.publicInput :=
    (Soundness.HostHintQueueBoundary.projected_publicInput _).trans
      ((HostFinalMemory.baseWitness_publicInput _).trans (HostObserved.baseWitness_publicInput w))
  rw [← source_ledger ctx w,← head]
  exact installed_contract (sourceCheck ctx) host rfl (LocalSourceBoundary.count_bound ctx.image ctx.source)
    (LocalSourceBoundary.checks_iff ctx.image ctx.source _ _)

private theorem sail_contract (ctx : InstalledAssembly.Context) (w : EnsembleWitness (base ctx.image ctx.source ctx.target (last ctx))) :
    Contract (w.interactionsWith (ExecutionBoundaryCheck.sail.channel ctx)) 14 (SailBoundary.Spec ctx.source ctx.target w.publicInput) := by
  let sail := sailWitness ctx w
  have head : sail.publicInput = w.publicInput := (HostOrdinaryReceipts.baseWitness_publicInput (HostObserved.producerWitness w)).trans (HostObserved.producerWitness_publicInput w)
  rw [← sail_ledger ctx w,← head]
  exact installed_contract (sailCheck ctx) sail rfl (SailBoundary.count_bound ctx.source ctx.target) (SailBoundary.checks_iff _ _ _ _)

/-- All fourteen or sixteen signed physical occurrences are retained. On an arbitrary
spatial witness they fit and balance precisely when the supplied public header meets the corresponding contract. -/
theorem ExecutionBoundaryCheck.ledger_iff (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck)
    (w : EnsembleWitness (withCumulativeResources ctx)) :
    let xs := w.interactionsWith (k.channel ctx)
    xs.length = k.sites ∧ (((Balance.logUp (F := F)).fits xs.length ∧ LogUpBalanced xs) ↔ k.Spec ctx w.publicInput) := by
  change Contract _ _ _
  rw [← original_ledger ctx k w,← supervisor_header ctx w]
  cases k with
  | source => exact source_contract ctx _
  | sail => exact sail_contract ctx _

/-- A release execution supplies both predicates at its own public header. -/
theorem ExecutionBoundaryCheck.canonical_spec (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events) :
    k.Spec ctx ctx.header := by
  have specs := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs
  cases k with
  | source => exact specs.2.1
  | sail => exact specs.2.2.2.1

private theorem checked_of_contract {xs : List (Interaction F)} {count : Nat} {meaning : Prop}
    (result : Contract xs count meaning) (holds : meaning) : CheckedLedger xs count := by
  obtain ⟨fit,paid⟩ := result.2.mpr holds
  exact ⟨result.1,paid,fit,Balance.logUp.balancedInteractions_of_balanced _ fit paid⟩

/-- Either public execution boundary is funded on every read-observer witness at the compiler's canonical header. -/
theorem ExecutionBoundaryCheck.funded (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (w : EnsembleWitness (withCumulativeResources ctx)) (header : w.publicInput = ctx.header) :
    CheckedLedger (w.interactionsWith (k.channel ctx)) k.sites := by
  apply checked_of_contract (k.ledger_iff ctx w)
  exact header.symm ▸ k.canonical_spec ctx execution

end SP1Clean.Export.NativeShard.SpatialReads
