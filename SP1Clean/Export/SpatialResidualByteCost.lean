import SP1Clean.Export.SpatialOriginalBytePartition
import SP1Clean.Export.SpatialOriginalByteReaders
import SP1Clean.Export.SpatialBoundaryByteReaders
import SP1Clean.Export.OriginalResidualByteWidths

/-! # Weighted Byte cost of the remaining physical supervisor slots

The 43 residual slots reduce to independently padded register and clock boundaries,
HALT, the two commitment banks and ordinary observation. Every other term vanishes
because the registered circuit has zero Byte width at every height.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen WriteSourceRegistry WriteProbe.AccessInventory
open OriginalResidualByteWidths (sites)
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
private abbrev finish (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
variable (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))

private abbrev height (i : Fin 98) := (originalTable ctx w i).length
private noncomputable abbrev cost (i : Fin 98) := ((originalTable ctx w i).interactionsWith byte).length

private theorem original_cost (i : Fin 98) (later : 3 ≤ i.val) (rom : i.val ≠ 6) (c : Component F)
    (found : (base ctx.image ctx.source ctx.target (finish ctx)).tables[i.val]? = some c) :
    cost ctx w i = height ctx w i * sites c := by
  rw [cost,Table.interactionsWith_length]
  exact congrArg ((originalTable ctx w i).length * ·) ((congrArg List.length
    (original_table_operations ctx w i later rom c found byte (ne_of_apply_ne RawChannel.name (by decide)))).trans
    (WriteSparseByteCapacity.named_width c (List.mem_of_getElem? found)))

private theorem control_cost (i : Fin 98) (id : WriteMixedControlTables.Index) (atSlot : i.val = WriteMixedControlTables.position id) :
    cost ctx w i = height ctx w i * sites (WriteMixedControlTables.component id) := by
  have late : 6 < i.val := by rw [atSlot]; rcases id with _ | _ | _ | _ | _ | (_|_) <;> decide
  apply original_cost _ _ i (by omega) (by omega)
  rw [atSlot,WriteMixedControlTables.registered_at]

private theorem host_cost (i : Fin 98) (id : WriteMixedHostTables.Index) (atSlot : i.val = WriteMixedHostTables.position id) :
    cost ctx w i = height ctx w i * sites (WriteMixedHostTables.component id) := by
  have late : 6 < i.val := by
    rw [atSlot]
    cases id <;> simp only [WriteMixedHostTables.position] <;> omega
  apply original_cost _ _ i (by omega) (by omega)
  rw [atSlot,WriteMixedHostTables.registered_at]

private theorem fixed_silent (i : Fin 98) (id : WriteMixedFixedResources.Index) (late : 6 < i.val)
    (atSlot : i.val = WriteMixedFixedResources.position id) (other : id ≠ .check true) : cost ctx w i = 0 := by
  rw [original_cost ctx w i (by omega) (by omega) _ (atSlot ▸ WriteMixedFixedResources.registered_at _ _ _ _ id),
    OriginalResidualByteWidths.fixed _ _ _ _ other,Nat.mul_zero]

private theorem unused : ∀ i ∈ ([6,59,60,61,62,65,82,83,86,87,88,89,91,92,93,94,96,97] : List (Fin 98)), cost ctx w i = 0 := by
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrArg List.length (rom_silent ctx w)
  · exact fixed_silent ctx w _ (.initial false) (by decide) rfl (by decide)
  · exact fixed_silent ctx w _ (.initial true) (by decide) rfl (by decide)
  · exact fixed_silent ctx w _ (.permission false) (by decide) rfl (by decide)
  · exact fixed_silent ctx w _ (.permission true) (by decide) rfl (by decide)
  · rw [control_cost ctx w _ .noop rfl,OriginalResidualByteWidths.other_control.1,Nat.mul_zero]
  · rw [control_cost ctx w _ (.hintLength false) rfl,OriginalResidualByteWidths.other_control.2,Nat.mul_zero]
  · rw [control_cost ctx w _ (.hintLength true) rfl,OriginalResidualByteWidths.other_control.2,Nat.mul_zero]
  · exact fixed_silent ctx w _ (.hint false) (by decide) rfl (by decide)
  · exact fixed_silent ctx w _ (.hint true) (by decide) rfl (by decide)
  · rw [host_cost ctx w _ (.bank false none) rfl,OriginalResidualByteWidths.bank]; exact Nat.mul_zero _
  · rw [host_cost ctx w _ (.bank true none) rfl,OriginalResidualByteWidths.bank]; exact Nat.mul_zero _
  · rw [host_cost ctx w _ (.observation 1) rfl,OriginalResidualByteWidths.observation]; exact Nat.mul_zero _
  · rw [host_cost ctx w _ (.observation 2) rfl,OriginalResidualByteWidths.observation]; exact Nat.mul_zero _
  · rw [host_cost ctx w _ (.observation 3) rfl,OriginalResidualByteWidths.observation]; exact Nat.mul_zero _
  · exact fixed_silent ctx w _ (.check false) (by decide) rfl (by decide)
  · exact fixed_silent ctx w _ (.final false) (by decide) rfl (by decide)
  · exact fixed_silent ctx w _ (.final true) (by decide) rfl (by decide)

/-- Sum of the eight physical lane heights of one commitment bank. -/
def bankHeight (d : Bool) := ((List.finRange 8).map fun slot => height ctx w (bankIndex d slot)).sum

/-- The entire residual Byte inventory as a function of its actual physical table heights. -/
theorem originalResidualByteSites_eq :
    let h := fun i : Fin 98 => (originalTable ctx w i).length
    originalResidualByteSites ctx w = 5*(h 0 + h 3) + h 2 + h 5 + (6*h 55 + 6*h 56 + 4*h 90) +
      (8*h 57 + h 64) + 5*(bankHeight ctx w false + bankHeight ctx w true) := by
  intro h
  have source := boundary_source_widths ctx w
  have start : cost ctx w 0 = h 0 * 5 := (Table.interactionsWith_length ..).trans (congrArg (h 0 * ·) source.1)
  have seal₁ : cost ctx w 2 = h 2 := (Table.interactionsWith_length ..).trans ((congrArg (h 2 * ·) source.2.1).trans (Nat.mul_one _))
  have seal₂ : cost ctx w 5 = h 5 := (Table.interactionsWith_length ..).trans ((congrArg (h 5 * ·) source.2.2).trans (Nat.mul_one _))
  have fin : cost ctx w 3 = h 3 * 5 := (original_cost ctx w 3 (by decide) (by decide) _
    (original_at _ _ _ _ (.finalizer false))).trans (congrArg (h 3 * ·) (WriteSparseByteCapacity.register_boundary_sites ctx.source.sail.memorySnapshot).2.1)
  have bump : cost ctx w 55 = h 55 * 6 := (original_cost ctx w 55 (by decide) (by decide) _ (original_at _ _ _ _ .refresh)).trans
    (congrArg (h 55 * ·) OriginalResidualByteWidths.refresh.1)
  have state : cost ctx w 56 = h 56 * 6 := (control_cost ctx w 56 .stateBump rfl).trans (congrArg (h 56 * ·) OriginalResidualByteWidths.refresh.2)
  have padding : cost ctx w 57 = h 57 * 8 := (control_cost ctx w 57 .haltPadding rfl).trans (congrArg (h 57 * ·) OriginalResidualByteWidths.halt.1)
  have halt : cost ctx w 64 = h 64 := (control_cost ctx w 64 .halt rfl).trans ((congrArg (h 64 * ·) OriginalResidualByteWidths.halt.2).trans (Nat.mul_one _))
  have obs : cost ctx w 90 = h 90 * 4 := (host_cost ctx w 90 (.observation 0) rfl).trans (congrArg (h 90 * ·) (OriginalResidualByteWidths.observation 0))
  have bank (d : Bool) : (((List.finRange 8).map (bankIndex d)).map (cost ctx w)).sum = bankHeight ctx w d * 5 := by
    rw [List.map_map,bankHeight,← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro slot _
    exact (host_cost ctx w _ (.bank d (some slot)) rfl).trans (congrArg (height ctx w _ * ·) (OriginalResidualByteWidths.bank d (some slot)))
  have quiet : (([6,59,60,61,62,65,82,83,86,87,88,89,91,92,93,94,96,97] : List (Fin 98)).map (cost ctx w)).sum = 0 :=
    List.sum_eq_zero (fun _ inside => by obtain ⟨i,member,rfl⟩ := List.mem_map.mp inside; exact unused ctx w i member)
  change (originalResidualSlots.map (cost ctx w)).sum = _
  unfold originalResidualSlots
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,quiet,bank]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,start,seal₁,fin,seal₂,bump,state,padding,halt,obs]
  omega

end SP1Clean.Export.NativeShard.SpatialReads
