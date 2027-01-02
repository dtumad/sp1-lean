module

public import SP1Clean.Export.BootGeometry
public import SP1Clean.Export.WriteMixedFixedResources

/-! # Public tables retained by the boot installation

The reference assembly has the same image, limits and declarations as the
private opening. Compare the two ordered inventories through each installation
step. Only the specialized providers, their two readers and three terminals
are omitted. The result identifies complete components at every other index.
-/

public section

namespace SP1Clean.Export.BootExecution.Retained
open Clean.Air.Flat Semantics FormalModel Machine Soundness NativeShard

/-- Order of the shared fixed-column checks. The suffix accompanies the hint nodes. -/
@[expose] def providers : List Nat :=
  [WriteMixedFixedResources.position (.final false), WriteMixedFixedResources.position (.final true),
   WriteMixedFixedResources.position (.hint false), 123, WriteMixedFixedResources.position (.hint true),
   108, 105, 110]

/-- Target readers have unchanged fixed columns but use the new memory predicates. -/
@[expose] def readers : List Nat :=
  [WriteMixedFixedResources.position (.check false), WriteMixedFixedResources.position (.check true)]

/-- The three terminals use expressions supplied by the boundary. -/
@[expose] def terminals : List Nat := [109, 112, 129]

/-- All physical positions handled separately when comparing two boot assemblies. -/
@[expose] def replaced : List Nat := providers ++ readers ++ terminals

-- Local indices are translated to their positions in the complete assembly.
private def Agree (start : Nat) (xs ys : List (Component SP1Field)) : Prop :=
  ∀ i : Nat, start + i ∉ replaced → xs[i]? = ys[i]?

section
variable {start : Nat} {xs ys zs ws : List (Component SP1Field)} {x y : Component SP1Field}

private theorem Agree.refl : Agree start xs xs := fun _ _ => rfl

private theorem Agree.cons (head : x = y ∨ start ∈ replaced) (tail : Agree (start+1) xs ys) :
    Agree start (x :: xs) (y :: ys) := by
  intro i outside
  cases i with
  | zero => exact congrArg some (head.resolve_right outside)
  | succ i => exact tail i (by rwa [show start + 1 + i = start + i.succ by omega])

private theorem Agree.append (n : Nat) (left : xs.length = n) (right : ys.length = n)
    (front : Agree start xs ys) (back : Agree (start+n) zs ws) :
    Agree start (xs ++ zs) (ys ++ ws) := by
  intro i outside
  by_cases inside : i < n
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact front i outside
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), left, right]
    exact back _ (by rwa [show start + n + (i - n) = start + i by omega])

private theorem Agree.drop (n : Nat) (same : Agree start xs ys) :
    Agree (start+n) (xs.drop n) (ys.drop n) := by
  intro i outside
  rw [List.getElem?_drop, List.getElem?_drop]
  exact same _ (by rwa [← Nat.add_assoc])

private theorem Agree.update {j : Nat} (slot : x = y ∨ start + j ∈ replaced) (same : Agree start xs ys) :
    Agree start (xs.set j x) (ys.set j y) := by
  intro i outside
  by_cases eq : j = i
  · subst j
    rw [List.getElem?_set_self', List.getElem?_set_self', same i outside, slot.resolve_right outside]
  · rw [List.getElem?_set_ne eq, List.getElem?_set_ne eq]
    exact same i outside

private theorem Agree.map {f : Nat → Component SP1Field → Component SP1Field} (same : Agree start xs ys) :
    Agree start (xs.mapIdx f) (ys.mapIdx f) := by
  intro i outside
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx, same i outside]

end

-- The first 63 tables only depend on the boot Sail snapshot. The 21 receivers
-- and two word handlers precede the two private incoming hint providers.
private theorem before_checks (image : ProgramImage) (s t : ExecutionSnapshot) (sail : s.sail = t.sail) :
    Agree 0 (HostFinalMemory.beforeChecks (p := SP1Prime) image s HostCallReceivers.available
      (HostHintReadLocal.sourceResources s.host.io.hints))
      (HostFinalMemory.beforeChecks image t HostCallReceivers.available
        (HostHintReadLocal.sourceResources t.host.io.hints)) := by
  unfold HostFinalMemory.beforeChecks HostLocalCore.tables
  refine Agree.append 63 ?_ ?_ ?_ ?_
  · rw [List.length_set, ProtectedLocalCore.tables_length]
  · rw [List.length_set, ProtectedLocalCore.tables_length]
  · have same : ProtectedLocalCore.tables (p := SP1Prime) image s =
        ProtectedLocalCore.tables image t := by
      unfold ProtectedLocalCore.tables LocalCore.tables LocalCore.afterSourceTables
      rw [sail]
    rw [same]
    exact Agree.refl
  · refine Agree.append 21 rfl rfl Agree.refl ?_
    refine Agree.append 2 rfl rfl Agree.refl ?_
    unfold HostHintReadLocal.sourceResources HostHintReadLocal.bankResources
    exact Agree.append 4 rfl rfl
      (Agree.cons (Or.inr (by decide)) (Agree.cons (Or.inr (by decide)) Agree.refl)) Agree.refl

private theorem target (s t : MemorySnapshot) :
    Agree 94 (FinalMemoryChecks.checkTables (p := SP1Prime) s) (FinalMemoryChecks.checkTables t) := by
  unfold FinalMemoryChecks.checkTables
  iterate 4 refine Agree.cons (Or.inr (by decide)) ?_
  exact Agree.refl

private theorem supervisor (image : ProgramImage) (s t s' t' : ExecutionSnapshot)
    (last last' : HostHintQueue.State SP1Field) (sail : s.sail = s'.sail) :
    Agree 0 (WriteSourceRegistry.base image s t last).tables
      (WriteSourceRegistry.base image s' t' last').tables := by
  simp only [WriteSourceRegistry.base, HostObserved.ensemble, ClosedVerifier.withInteractions,
    HostObserved.producers, HostOrdinaryReceipts.ensemble, HostSailBoundary.ensemble,
    PublicVerifier.install, HostFinalMemory.tables_eq]
  refine Agree.map ?_
  iterate 3 refine Agree.update (Or.inl rfl) ?_
  refine Agree.append 94 ?_ ?_ (before_checks image s s' sail) (target _ _)
  all_goals exact (HostFinalMemory.prefix_length ..).trans rfl

-- The observer contributes nineteen roles. Both ends of the stream, queue
-- and block protocols live in the five separately installed components.
private theorem observer (s t s' t' : ExecutionSnapshot) :
    Agree 98 (WriteObservationAssembly.tables s t) (WriteObservationAssembly.tables s' t') := by
  unfold WriteObservationAssembly.tables
  iterate 7 refine Agree.cons (Or.inl rfl) ?_
  refine Agree.cons (Or.inr (by decide)) ?_
  iterate 2 refine Agree.cons (Or.inl rfl) ?_
  iterate 3 refine Agree.cons (Or.inr (by decide)) ?_
  refine Agree.cons (Or.inl rfl) ?_
  refine Agree.cons (Or.inr (by decide)) ?_
  exact Agree.refl

private abbrev reference (c : BootClaim) := context c [] (c.boot [])
variable (c : BootClaim) (hs : List Bytes) (t : ExecutionSnapshot)

private theorem native :
    Agree 0 (NativeShard.assembly (context c hs t)).tables (NativeShard.assembly (reference c)).tables := by
  simp only [SpatialReads.original_components, WriteSourceRegistry.tables_eq, List.append_assoc]
  refine Agree.append 98 ?_ ?_ (Agree.map (supervisor c.image (c.boot hs) t (c.boot []) (c.boot []) _ _ rfl))
    (Agree.append 19 rfl rfl (observer _ _ _ _) Agree.refl)
  all_goals rw [List.length_mapIdx, WriteSourceRegistry.base_length]

private theorem spatial :
    Agree 0 (SpatialReads.assembly (context c hs t)).tables (SpatialReads.assembly (reference c)).tables := by
  rw [(SpatialReads.appended _).tables, (SpatialReads.appended _).tables]
  refine Agree.append 118 (OrderedGaps.table_count _) (OrderedGaps.table_count _) ?_ Agree.refl
  rw [OrderedGaps.boundary_layout, OrderedGaps.boundary_layout]
  exact Agree.append 3 rfl rfl Agree.refl
    (Agree.append 3 rfl rfl Agree.refl (Agree.drop 6 (native c hs t)))

open NativeShard.SpatialReads

-- Expose only the table operations, leaving the channel registry and all
-- dependent freshness proofs folded.
attribute [local irreducible] SpatialReads.assembly

private theorem counter_layout (ctx : InstalledAssembly.Context) :
    (SpatialReads.withEventCounter ctx).tables =
      (SpatialReads.assembly ctx).tables.set (SpatialReads.programSlot ctx).index.val
        (FixedProgramProvider.EventCount.component (ProgramCounterInstallation.name (SpatialReads.assembly ctx)) ctx.image) ++
      [WeightedCounter.component (ProgramCounterInstallation.name (SpatialReads.assembly ctx))
        ctx.limits.events] := by
  unfold SpatialReads.withEventCounter
  rw [(ProgramCounterInstallation.appended _ _ _ _).tables]
  refine congrArg₂ List.append ?_ rfl
  rfl

attribute [local irreducible] SpatialReads.withEventCounter

private theorem host_layout (ctx : InstalledAssembly.Context) :
    (HostResources.assembly ctx).tables =
      (((SpatialReads.withEventCounter ctx).tables.set (SpatialReads.dispatchSlot ctx).index.val
        (CumulativeBudget.ReadSource.component (HostResources.names ctx))).set (HostResources.prefixHint ctx).index.val
        (CumulativeBudget.HintSource.component (HostResources.names ctx))) ++
        [CumulativeBudget.additionComponent (HostResources.names ctx),
         CumulativeBudget.terminalComponent (HostResources.names ctx) (HostResources.limits ctx) (by decide)] := by
  rw [(HostResources.appended ctx).tables]
  refine congrArg₂ List.append ?_ rfl
  rfl

attribute [local irreducible] HostResources.assembly

private theorem hint_layout (ctx : InstalledAssembly.Context) :
    (HintPeaks.assembly ctx).tables =
      (((HostResources.assembly ctx).tables.set (HostResources.sealSlot ctx).index.val
        (HostResources.allocationSeal ctx)).set (HintPeaks.allocator ctx).index.val
        HintNodeOccupancy.AllocationSource.component) ++ HintPeaks.extra ctx := by
  rw [(HintPeaks.appended ctx).tables]
  refine congrArg₂ List.append ?_ rfl
  rfl

attribute [local irreducible] HintPeaks.assembly

private theorem payload_layout (ctx : InstalledAssembly.Context) :
    (Payload.assembly ctx).tables =
      (HintPeaks.assembly ctx).tables.mapIdx (Payload.decorate ctx) ++ Payload.extra ctx := by
  rw [(Payload.appended ctx).tables]
  refine congrArg₂ List.append ?_ rfl
  rfl

attribute [local irreducible] Payload.assembly

private theorem counted
    (pc : ProgramCounterInstallation.name (SpatialReads.assembly (context c hs t)) =
      ProgramCounterInstallation.name (SpatialReads.assembly (reference c))) :
    Agree 0 (SpatialReads.withEventCounter (context c hs t)).tables (SpatialReads.withEventCounter (reference c)).tables := by
  rw [counter_layout, counter_layout, pc]
  simp only [SpatialReads.programSlot, TableSlot.ofGetElem?_index]
  refine Agree.append 120 ?_ ?_ (Agree.update (Or.inl rfl) (spatial c hs t)) Agree.refl
  all_goals rw [List.length_set, SpatialReads.table_count]

private theorem host (same : Agree 0 (SpatialReads.withEventCounter (context c hs t)).tables
      (SpatialReads.withEventCounter (reference c)).tables)
    (names : HostResources.names (context c hs t) = HostResources.names (reference c)) :
    Agree 0 (HostResources.assembly (context c hs t)).tables (HostResources.assembly (reference c)).tables := by
  rw [host_layout, host_layout, names]
  simp only [HostResources.prefixHint, CumulativeInstallation.markedOther, TableSlot.setOther,
    HostResources.hintSlot, SpatialReads.dispatchSlot, TableSlot.ofGetElem?_index]
  refine Agree.append 121 ?_ ?_ (Agree.update (Or.inl rfl) (Agree.update (Or.inl rfl) same)) Agree.refl
  all_goals rw [List.length_set, List.length_set, SpatialReads.withEventCounter_count]

private theorem peaks (same : Agree 0 (HostResources.assembly (context c hs t)).tables
    (HostResources.assembly (reference c)).tables) :
    Agree 0 (HintPeaks.assembly (context c hs t)).tables (HintPeaks.assembly (reference c)).tables := by
  rw [hint_layout, hint_layout]
  simp only [HostResources.sealSlot, HintPeaks.allocator, TableSlot.ofGetElem?_index]
  refine Agree.append 123 ?_ ?_
    (Agree.update (Or.inl rfl) (Agree.update (Or.inr (by decide)) same)) ?_
  · rw [List.length_set, List.length_set, HostResources.table_count]
  · rw [List.length_set, List.length_set, HostResources.table_count]
  · unfold HintPeaks.extra
    exact Agree.cons (Or.inr (by decide)) Agree.refl

private theorem decorate_eq (ctx other : InstalledAssembly.Context)
    (names : HostResources.names ctx = HostResources.names other) :
    Payload.decorate ctx = Payload.decorate other := by
  have same : Payload.publisher ctx = Payload.publisher other := by
    funext f
    cases f with
    | inl _ => rfl
    | inr _ => rw [Payload.publisher, Payload.publisher, names]
  unfold Payload.decorate
  rw [same]

private theorem extra :
    Agree 125 (Payload.extra (context c hs t)) (Payload.extra (reference c)) := by
  unfold Payload.extra
  iterate 4 refine Agree.cons (Or.inl rfl) ?_
  exact Agree.cons (Or.inr (by decide)) Agree.refl

/-- Outside the separately installed providers and terminals, the full physical
component is the one installed at the public reference boot. -/
theorem table_eq
    (pc : ProgramCounterInstallation.name (SpatialReads.assembly (context c hs t)) =
      ProgramCounterInstallation.name (SpatialReads.assembly (context c [] (c.boot []))))
    (names : HostResources.names (context c hs t) = HostResources.names (context c [] (c.boot [])))
    {i : Nat} (outside : i ∉ replaced) :
    (Payload.assembly (context c hs t)).tables[i]? =
      (Payload.assembly (context c [] (c.boot []))).tables[i]? := by
  have same : Agree 0 (Payload.assembly (context c hs t)).tables (Payload.assembly (reference c)).tables := by
    rw [payload_layout, payload_layout, decorate_eq _ _ names]
    refine Agree.append 125 ?_ ?_ (Agree.map (peaks c hs t (host c hs t (counted c hs t pc) names)))
      (extra c hs t)
    all_goals rw [List.length_mapIdx, HintPeaks.table_count]
  exact same i (by rwa [Nat.zero_add])

end SP1Clean.Export.BootExecution.Retained
