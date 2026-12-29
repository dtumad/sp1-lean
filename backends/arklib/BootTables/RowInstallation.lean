module

public import BootTables.Stable
public import CleanArkLib.Installation
public import SP1Clean.Export.BootGuards
public import SP1Clean.Export.BootPayloadTerminal
import SP1Clean.Export.BootSlotStreams
public import SP1Clean.Export.BootWriteTerminal

/-! # Connect the boot terminals to a public set of rows

The reference assembly only supplies shapes and the unchanged checks.
The three designated positions read the same parameters as the verifier.
No assertion is made about whether the reference boot itself can halt.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.RowInstallation
open Circuit Air.Flat Air.Flat.SlotEnsemble Semantics FormalModel Soundness Machine BootExecution
open NativeShard.SpatialReads.Payload
open CleanArkLib.TableSystem.Slots

attribute [local irreducible] assembly

/-- These eight physical positions have shared fixed-column checks. -/
@[expose] def replaced : List Nat := [86, 87, 96, 97, 105, 108, 110, 123]

/-- The circuit at each position, parametrized by the field terms supplied
to the two boundary ledgers and to the payload endpoints. -/
@[expose] def row (terms : BootVerifier.Terms) (z : Var BootPayload.Measurements SP1Field)
    (i : Nat) (a : Component SP1Field) : Equations SP1Field :=
  if i = 109 then ⟨BootQueueSeal.constraints terms.queue, BootQueueSeal.ports terms.queue⟩
  else if i = 112 then ⟨BootWriteTerminal.constraints terms.cursor, BootWriteTerminal.interactions terms.cursor⟩
  else if i = 129 then ⟨BootPayload.constraints, BootPayload.ports z⟩
  else .ofComponent a

/-- The externally padded pulls occupy their own ledger. -/
@[expose] def setup (c : BootClaim) (caps : Vector Nat 130) (terms : BootVerifier.Terms)
    (z : Var BootPayload.Measurements SP1Field) : Installation SP1Field :=
  let ref := context c [] (c.boot [])
  ⟨blocks (assembly ref) (capacities ref caps), row terms z,
    (assembly ref).channels, BootVerifier.interactions c terms []⟩

private theorem payloadAt (ctx : InstalledAssembly.Context) :
    (assembly ctx).tables[129]? = some (BoundaryPayload.endpointsComponent ctx.limits.boundaryBytes
      (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes)) := by
  have len : (marked ctx).tables.length = 125 :=
    (preserved ctx).length.symm.trans (NativeShard.SpatialReads.HintPeaks.table_count ctx)
  rw [(appended ctx).tables, List.getElem?_append_right (by omega), len]
  rfl

open FixedCellConstraints (columns)

private theorem readers (x y : InstalledAssembly.Context) (ram : Bool) :
    columns (TraceGen.MixedTargetMemory.checkComponent x.target.sail.memorySnapshot ram) =
      columns (TraceGen.MixedTargetMemory.checkComponent y.target.sail.memorySnapshot ram) := by
  cases ram <;> trans none <;> rfl

private theorem seal_fixed (x y : InstalledAssembly.Context) :
    columns (NativeShard.SpatialReads.HostResources.allocationSeal x) =
      columns (NativeShard.SpatialReads.HostResources.allocationSeal y) := by
  trans some (1, FixedCellConstraints.expressions (HostHintSnapshot.Seal.generation (p := SP1Prime))) <;> rfl

private theorem close_fixed (x y : InstalledAssembly.Context) :
    columns (WriteEffects.closeComponent (p := SP1Prime) x.source x.target) =
      columns (WriteEffects.closeComponent y.source y.target) := by
  trans some (1, FixedCellConstraints.expressions (WriteEffects.closeGeneration (p := SP1Prime))) <;> rfl

private theorem payload_fixed (l a b u v : Nat) :
    columns (BoundaryPayload.endpointsComponent (p := SP1Prime) l a b) =
      columns (BoundaryPayload.endpointsComponent l u v) := by
  unfold FixedCellConstraints.columns
  rfl

private theorem fixed_eq (c : BootClaim) (hs : List Bytes) (t : ExecutionSnapshot)
    {i : Nat} {a b : Component SP1Field} (outside : i ∉ replaced)
    (ref : (assembly (context c [] (c.boot []))).tables[i]? = some a)
    (hit : (assembly (context c hs t)).tables[i]? = some b) :
    columns a = columns b := by
  by_cases special : i ∈ Retained.replaced
  · have exceptional : i ∈ [94, 95, 109, 112, 129] := by
      have partition : Retained.replaced.Perm (replaced ++ [94, 95, 109, 112, 129]) := by decide
      exact (List.mem_append.mp (partition.mem_iff.mp special)).resolve_left outside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at exceptional
    have read (ctx : InstalledAssembly.Context) (ram : Bool) :=
      List.getElem?_eq_getElem (targetCheckSlot ctx ram).index.isLt |>.trans
        (congrArg some (targetCheckSlot ctx ram).component_eq)
    rcases exceptional with rfl | rfl | rfl | rfl | rfl
    · have at94 (x : InstalledAssembly.Context) : (assembly x).tables[94]? =
          some (TraceGen.MixedTargetMemory.checkComponent x.target.sail.memorySnapshot false) := read x false
      rw [at94, Option.some.injEq] at ref hit
      subst a b
      exact readers (context c [] (c.boot [])) (context c hs t) false
    · have at95 (x : InstalledAssembly.Context) : (assembly x).tables[95]? =
          some (TraceGen.MixedTargetMemory.checkComponent x.target.sail.memorySnapshot true) := read x true
      rw [at95, Option.some.injEq] at ref hit
      subst a b
      exact readers (context c [] (c.boot [])) (context c hs t) true
    · rw [SlotCapacity.sealAt, Option.some.injEq] at ref hit
      subst a b
      exact seal_fixed (context c [] (c.boot [])) (context c hs t)
    · rw [SlotCapacity.closeAt, Option.some.injEq] at ref hit
      subst a b
      exact close_fixed (context c [] (c.boot [])) (context c hs t)
    · rw [payloadAt, Option.some.injEq] at ref hit
      subst a b
      exact payload_fixed _ _ _ _ _
  · have same := Retained.table_eq c hs t (Registry.pc_name _ _ rfl) (Registry.host_names _ _ rfl) special
    rw [hit, ref] at same
    cases Option.some.inj same
    rfl

/-- All three projections, including the payload obligation on both endpoints. -/
theorem aligned (c : BootClaim) (caps : Vector Nat 130) (hs : List Bytes) (t : ExecutionSnapshot)
    (small : Gadgets.ByteChunks.cost t.host.io.hints < SP1Prime)
    (pre : Gadgets.ByteChunks.cost c.publicInputs.hints < SP1Prime)
    (checks : List FixedCheck) (cover : ∀ i ∈ replaced, ∃ check ∈ checks, i ∈ check.positions)
    {z : BootPayload.Measurements SP1Field} (measured : BootPayload.Measured c.limits.boundaryBytes
      ((c.boot hs).resources .boundaryBytes) (t.resources .boundaryBytes) z) :
    (setup c caps (BootVerifier.literals c hs t)
      (const (M := fields 3) z.1, const (M := fields 3) z.2)).Aligned
        (assembly (context c hs t)) (capacities (context c hs t) caps)
        (FinalMemoryChange.channel (p := SP1Prime)).toRaw checks := by
  let ref := context c [] (c.boot [])
  let ctx := context c hs t
  refine ⟨slot_geometry_eq ref ctx caps rfl, ?_, Registry.channels ref ctx rfl, ?_⟩
  · intro i a b ha hb
    change ((blocks (assembly ref) (capacities ref caps)).map Block.component)[i]? = some a at ha
    rw [blocks_components] at ha
    have fixed (outside : ∀ check ∈ checks, i ∉ check.positions) :=
      fixed_eq c hs t (i := i) (by
        intro member
        obtain ⟨k, hk, contains⟩ := cover i member
        exact outside k hk contains) ha hb
    by_cases terminal : i ∈ Stable.terminals
    · simp only [Stable.terminals, List.mem_cons, List.not_mem_nil, or_false] at terminal
      rcases terminal with rfl | rfl | rfl
      · rw [SlotCapacity.sealAt, Option.some.injEq] at hb
        subst b
        exact ⟨(BootQueueSeal.constraints_eq c (c.boot hs).host.io.hints t.host.io.hints).symm,
          congrArg (List.map CleanArkLib.TableSystem.Wiring.site)
            (BootQueueSeal.ports_eq c (c.boot hs).host.io.hints t.host.io.hints).symm, fixed⟩
      · rw [SlotCapacity.closeAt, Option.some.injEq] at hb
        subst b
        exact ⟨(BootWriteTerminal.constraints_eq (c.boot hs) t).symm,
          congrArg (List.map CleanArkLib.TableSystem.Wiring.site)
            (BootWriteTerminal.interactions_eq (c.boot hs) t).symm, fixed⟩
      · rw [payloadAt, Option.some.injEq] at hb
        subst b
        exact ⟨(BootPayload.constraints_eq measured.1).symm,
          congrArg (List.map CleanArkLib.TableSystem.Wiring.site) (BootPayload.ports_eq measured).symm, fixed⟩
    · have same := Stable.row c hs t small pre terminal hb ha
      simp only [Stable.terminals, List.mem_cons, List.not_mem_nil, or_false, not_or] at terminal
      refine ⟨?_, ?_, fixed⟩
      · simp only [setup, row, ite_eq_right terminal.1, ite_eq_right terminal.2.1, ite_eq_right terminal.2.2,
          Equations.ofComponent, same.gates]
      · simp only [setup, row, ite_eq_right terminal.1, ite_eq_right terminal.2.1, ite_eq_right terminal.2.2, Equations.ofComponent]
        exact Eq.symm same.sites
  · intro name other
    rw [BootVerifier.interactions_eq]
    exact BootVerifier.filter_changes c _ t name other

end SP1Clean.Export.BootTables.RowInstallation
