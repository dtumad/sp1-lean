import SP1Clean.Export.BootExecution
import ToClean.Air.SlotEnsemble

/-! # Public field layout of the installed boot tables

Table contents and checks may refer to both snapshots. The number of fields in each row
is independent of these values. The event limit sets the bit width of the event counter.
Together with the 130 public capacities it determines every physical offset and the
total length of the assignment. The result concerns layout alone.
-/

namespace SP1Clean.Export.BootExecution
open Air.Flat Machine Soundness Semantics
open NativeShard.SpatialReads NativeShard.SpatialReads.Payload

/-- Transport the public registry's capacities to the installed table indices. -/
def capacities (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :
    Vector Nat (Payload.assembly ctx).tables.length := caps.cast (Payload.table_count ctx).symm

/-- Field layout for one installation at the public physical capacities. -/
abbrev SlotInput (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :=
  fields (SlotEnsemble.width (Payload.assembly ctx) (capacities ctx caps))

private theorem same_widths {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]
    {keep : RawChannel F → Prop} {a b : Ensemble F P} (same : Ensemble.SameRows keep a b) :
    b.tables.map Component.width = a.tables.map Component.width := by
  apply List.ext_getElem
  · simp only [List.length_map, same.length]
  · intro i _ right
    rw [List.getElem_map, List.getElem_map]
    exact (same.slot ⟨i, by simpa only [List.length_map] using right⟩).width.symm

-- Compare the input and witness counts separately. Computing their sum too early
-- makes reduction recurse through large RAM and payload widths.
private def dimensions {F : Type} [FiniteField F] (c : Component F) :=
  (ProvableType.size c.Input, c.circuit.localLength (varFromOffset c.Input 0))

private theorem widths_eq {F : Type} [FiniteField F] {a b : List (Component F)}
    (same : (a.map dimensions == b.map dimensions) = true) :
    a.map Component.width = b.map Component.width := by
  have width : (Component.width : Component F → Nat) =
      (fun d => d.1 + d.2) ∘ dimensions :=
    funext fun c => GeneralFormalCircuit.size_eq c.circuit
  rw [width, ← List.map_map, ← List.map_map, eq_of_beq same]

open FixedProgramProvider.Preprocessed in
private theorem program_width (image : ProgramImage) :
    (FixedProgramProvider.Preprocessed.component (p := SP1Prime) image).width = ProvableType.size Input := by
  rw [Component.width, GeneralFormalCircuit.size_eq]
  -- Empty ROMs constrain the count to zero. Neither branch allocates a local witness.
  change ProvableType.size Input +
    (if rows (p := SP1Prime) image = [] then _ else _ : GeneralFormalCircuit (ZMod SP1Prime) Input unit).localLength
      (varFromOffset Input 0) = _
  split <;> rfl

private abbrev finish (ctx : InstalledAssembly.Context) :=
  HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

-- The replace function selects a fixed receipt for each instruction slot.
private theorem replace_widths {a b : List (Component (ZMod SP1Prime))}
    (same : a.map Component.width = b.map Component.width) :
    (a.mapIdx HostOrdinaryReceipts.replace).map Component.width =
      (b.mapIdx HostOrdinaryReceipts.replace).map Component.width := by
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_mapIdx] using congrArg List.length same
  · intro i left right
    simp only [List.length_map, List.length_mapIdx] at left right
    rw [List.getElem_map, List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx]
    unfold HostOrdinaryReceipts.replace
    split
    · rfl
    · have h := congrArg (fun xs : List Nat => xs[i]?) same
      simpa only [List.getElem?_map, List.getElem?_eq_getElem left, List.getElem?_eq_getElem right,
        Option.map_some, Option.some.injEq] using h

private theorem supervisor_widths (ctx other : InstalledAssembly.Context) :
    (WriteSourceRegistry.base ctx.image ctx.source ctx.target (finish ctx)).tables.map Component.width =
      (WriteSourceRegistry.base other.image other.source other.target (finish other)).tables.map Component.width := by
  simp only [WriteSourceRegistry.base, HostObserved.ensemble, ClosedVerifier.withInteractions,
    HostObserved.producers, HostOrdinaryReceipts.ensemble, HostSailBoundary.ensemble, PublicVerifier.install]
  apply replace_widths
  simp only [HostFinalMemory.tables_eq, HostFinalMemory.beforeChecks, HostLocalCore.tables,
    ProtectedLocalCore.tables, LocalCore.tables, LocalCore.afterSourceTables, NativeCore.afterInitialTables,
    List.map_set, List.map_append]
  -- Peel off fixed replacements and appends without evaluating the unchanged instruction circuits.
  repeat' first | refine congrArg₂ List.append ?_ ?_ | refine congrArg (fun xs : List ℕ => xs.set _ _) ?_
  all_goals first
    | with_reducible rfl
    | apply widths_eq; rfl
    | simp only [List.map_cons, List.map_nil, program_width]

private theorem native_widths (ctx other : InstalledAssembly.Context) :
    (NativeShard.assembly ctx).tables.map Component.width =
      (NativeShard.assembly other).tables.map Component.width := by
  simp only [original_components, List.map_append]
  rw [same_widths (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target (finish ctx)),
    same_widths (WriteSourceRegistry.sameRows other.image other.source other.target (finish other))]
  exact congrArg₂ List.append (congrArg₂ List.append (supervisor_widths ctx other) (widths_eq rfl)) (widths_eq rfl)

private theorem spatial_widths (ctx other : InstalledAssembly.Context) :
    (NativeShard.SpatialReads.assembly ctx).tables.map Component.width =
      (NativeShard.SpatialReads.assembly other).tables.map Component.width := by
  simp only [(NativeShard.SpatialReads.appended ctx).tables, (NativeShard.SpatialReads.appended other).tables,
    NativeShard.OrderedGaps.boundary_layout, List.map_append, List.map_drop, native_widths ctx other]
  exact congrArg₂ List.append (congrArg₂ List.append (widths_eq rfl) rfl) (widths_eq rfl)

private theorem counter_width (name : String) (events : ℕ) :
    (WeightedCounter.component (p := SP1Prime) name events).width =
      1 + (1 + Gadgets.BoundedNatural.width (Gadgets.BoundedNatural.ceiling SP1Prime events)) :=
  GeneralFormalCircuit.size_eq (WeightedCounter.circuit (p := SP1Prime) name events)

private theorem counted_widths (ctx other : InstalledAssembly.Context)
    (events : ctx.limits.events = other.limits.events) :
    (withEventCounter ctx).tables.map Component.width =
      (withEventCounter other).tables.map Component.width := by
  unfold withEventCounter
  rw [(ProgramCounterInstallation.appended _ _ _ _).tables,
    (ProgramCounterInstallation.appended _ _ _ _).tables, List.map_append, List.map_append,
    same_widths (ProgramCounterInstallation.decoration _ _ _),
    same_widths (ProgramCounterInstallation.decoration _ _ _)]
  rw [spatial_widths ctx other]
  simp only [List.map_cons, List.map_nil, counter_width, events]

private theorem host_widths (ctx other : InstalledAssembly.Context)
    (events : ctx.limits.events = other.limits.events) :
    (HostResources.assembly ctx).tables.map Component.width =
      (HostResources.assembly other).tables.map Component.width := by
  rw [(HostResources.appended ctx).tables, (HostResources.appended other).tables,
    List.map_append, List.map_append, same_widths (HostResources.retained ctx),
    same_widths (HostResources.retained other)]
  unfold HostResources.readPrefix
  rw [same_widths (CumulativeInstallation.retained _ _), same_widths (CumulativeInstallation.retained _ _)]
  exact congrArg₂ List.append (counted_widths ctx other events) (widths_eq rfl)

private theorem prefix_widths (ctx other : InstalledAssembly.Context)
    (events : ctx.limits.events = other.limits.events) :
    (HintPeaks.prior ctx).tables.map Component.width =
      (HintPeaks.prior other).tables.map Component.width := by
  change ((HostResources.assembly ctx).tables.set 109 (HostResources.allocationSeal ctx)).map _ =
    ((HostResources.assembly other).tables.set 109 (HostResources.allocationSeal other)).map _
  rw [List.map_set, List.map_set, host_widths ctx other events]
  have seals : [HostResources.allocationSeal ctx].map Component.width =
      [HostResources.allocationSeal other].map Component.width := widths_eq rfl
  exact congrArg (List.set _ 109) (List.cons.inj seals).1

private theorem payload_widths (ctx other : InstalledAssembly.Context) :
    (Payload.extra ctx).map Component.width = (Payload.extra other).map Component.width := by
  apply widths_eq
  rfl

/-- Fixing the public event limit determines the ordered field widths of all 130 installed tables. -/
theorem table_widths_eq (ctx other : InstalledAssembly.Context)
    (events : ctx.limits.events = other.limits.events) :
    (Payload.assembly ctx).tables.map Component.width =
      (Payload.assembly other).tables.map Component.width := by
  rw [(Payload.appended ctx).tables, (Payload.appended other).tables,
    List.map_append, List.map_append, same_widths (Payload.preserved ctx), same_widths (Payload.preserved other)]
  unfold Payload.prior
  rw [(HintPeaks.appended ctx).tables, (HintPeaks.appended other).tables,
    List.map_append, List.map_append, same_widths (HintPeaks.preserved ctx), same_widths (HintPeaks.preserved other)]
  exact congrArg₂ List.append (congrArg₂ List.append (prefix_widths ctx other events) (widths_eq rfl))
    (payload_widths ctx other)

attribute [local irreducible] Payload.assembly

private theorem layout_geometry {F : Type} [FiniteField F] (xs ys : List (Component F))
    (same : xs.map Component.width = ys.map Component.width) (caps : List Nat) (off : Nat) :
    ((SlotEnsemble.layout off (xs.zip caps)).map fun b => (b.offset, b.capacity, b.component.width)) =
      ((SlotEnsemble.layout off (ys.zip caps)).map fun b => (b.offset, b.capacity, b.component.width)) := by
  induction xs generalizing ys caps off with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      cases caps with
      | nil => simp
      | cons k ks =>
        simp only [List.zip_cons_cons, SlotEnsemble.layout, List.map_cons, head, ih ys tail]

/-- The public event limit and capacities determine each block's offset, capacity and row width. -/
theorem slot_geometry_eq (ctx other : InstalledAssembly.Context)
    (caps : Vector Nat 130) (events : ctx.limits.events = other.limits.events) :
    ((SlotEnsemble.blocks (Payload.assembly ctx) (capacities ctx caps)).map fun b =>
      (b.offset, b.capacity, b.component.width)) =
    ((SlotEnsemble.blocks (Payload.assembly other) (capacities other caps)).map fun b =>
      (b.offset, b.capacity, b.component.width)) := by
  simp only [SlotEnsemble.blocks, capacities, Vector.toList_cast]
  exact layout_geometry _ _ (table_widths_eq ctx other events) _ _

/-- The first field of every table can be located before opening any private rows. -/
theorem slot_offsets_eq (ctx other : InstalledAssembly.Context)
    (caps : Vector Nat 130) (events : ctx.limits.events = other.limits.events) :
    (SlotEnsemble.blocks (Payload.assembly ctx) (capacities ctx caps)).map SlotEnsemble.Block.offset =
      (SlotEnsemble.blocks (Payload.assembly other) (capacities other caps)).map SlotEnsemble.Block.offset := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map Prod.fst) (slot_geometry_eq ctx other caps events)

/-- The public event limit and capacities fix the complete assignment length. -/
theorem slot_width_eq (ctx other : InstalledAssembly.Context)
    (caps : Vector Nat 130) (events : ctx.limits.events = other.limits.events) :
    SlotEnsemble.width (Payload.assembly ctx) (capacities ctx caps) =
      SlotEnsemble.width (Payload.assembly other) (capacities other caps) := by
  have lengths := congrArg (List.map fun g : Nat × Nat × Nat => g.2.1 * (1 + g.2.2))
    (slot_geometry_eq ctx other caps events)
  simp only [List.map_map, Function.comp_def] at lengths
  rw [SlotEnsemble.width, SlotEnsemble.width, lengths]

open FormalModel FormalModel.Shard

/-- A verifier can compute the vector length before receiving either private input.
The boot snapshot serves only to read the row widths. -/
def cellCount (c : BootClaim) (caps : Vector Nat 130) : Nat :=
  let ctx := context c [] (c.boot [])
  SlotEnsemble.width (Payload.assembly ctx) (capacities ctx caps)

/-- Moving to an actual endpoint changes no field offsets or array bounds. -/
theorem cellCount_eq (c : BootClaim) (caps : Vector Nat 130) (hints : List Bytes) (t : ExecutionSnapshot) :
    cellCount c caps =
      SlotEnsemble.width (Payload.assembly (context c hints t)) (capacities (context c hints t) caps) :=
  slot_width_eq (context c [] (c.boot [])) (context c hints t) caps rfl

end SP1Clean.Export.BootExecution
