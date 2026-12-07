import SP1Clean.Export.BootProviderRows
import ToClean.Air.TableRegistry

/-! # Retained physical tables of the boot verifier

Instruction rows and Byte lookup providers occupy the original supervisor registry.
The final payload installation preserves their positions and applies its registered
publication to the component already installed there.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics FormalModel Machine
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] SpatialReads.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources Payload.assembly

/-- Resolve an original slot through resource accounting and the final payload publications. -/
theorem retained_component (ctx : InstalledAssembly.Context) {i : Nat} (lower : 3 ≤ i) (upper : i < 98)
    (rom : i ≠ 6) (hint : i ≠ 63) (oldComponent : Component Fp)
    (registered : (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target
      (HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints)).tables[i]? = some oldComponent) :
    (Payload.assembly ctx).tables[i]? = some (Payload.decorate ctx i oldComponent) := by
  have base := (spatial_component_at ctx ⟨i,upper⟩ lower).trans registered
  have old : (Payload.prior ctx).tables[i]? = some oldComponent := by
    rw [Payload.retains ctx (by omega)]
    change (((((HostResources.base ctx).tables.set 106 _) ++ _).set 63 _)[i]?) = _
    rw [List.getElem?_set_ne (by omega),List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; omega),
      List.getElem?_set_ne (by omega)]
    change ((((NativeShard.SpatialReads.assembly ctx).tables.set 6 _ ++ _)[i]?)) = _
    rw [List.getElem?_append_left (by rw [List.length_set,NativeShard.SpatialReads.table_count]; omega),
      List.getElem?_set_ne (by omega),base]
  rw [(Payload.appended ctx).tables]
  change (((Payload.prior ctx).tables.mapIdx (Payload.decorate ctx) ++ Payload.extra ctx)[i]?) = _
  rw [List.getElem?_append_left (by rw [List.length_mapIdx,HintPeaks.table_count]; omega),
    List.getElem?_mapIdx,old,Option.map_some]

end SP1Clean.Export.NativeShard.SpatialReads.Payload

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics FormalModel Machine NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime

/-- Delegate installed local predicates to one bounded Clean registry. Every other
selected table and every original occurrence still goes through the same native checker. -/
theorem checkRowsSelected_registry {α : Type} (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (Payload.assembly (context c hs target)))
    (component : α → Component Fp) (ids : List α) (capacity : α → Nat)
    (slot : (i : α) → TableSlot (Payload.assembly (context c hs target)).tables (component i))
    (rows channels : String → Bool)
    (selected : ∀ i ∈ ids, rows ((slot i).table w).component.circuit.name = true)
    (room : ∀ i ∈ ids, ((slot i).table w).length ≤ capacity i) :
    let delegated := ids.map fun i => (slot i).table w
    let cells := fun i => ((slot i).table w).table
    checkRowsSelected c hs target w rows channels = true ↔
      checkRowsSelected c hs target w (EnsembleCheck.exceptTables rows delegated) channels = true ∧
        (TableRegistry.circuit component capacity ids).Spec (TableRegistry.pack component capacity ids cells) := by
  intro delegated cells
  let ctx := context c hs target
  have split := (Payload.description ctx).checkSelected_splitTables w rows channels delegated
    (by intro t hit; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit; exact (slot i).table_mem w)
    (by intro t hit; obtain ⟨i,member,rfl⟩ := List.mem_map.mp hit; exact selected i member)
  have agree := TableRegistry.pack_iff component capacity ids (fun i => (slot i).table w)
    (fun i _ => (slot i).table_component w) room
    (fun i _ => Payload.lookupFree ctx _ (EnsembleWitness.component_mem_tables_of_mem ((slot i).table_mem w)))
  simp only [delegated,List.forall_mem_map] at split
  change (_ && (Payload.description ctx).checkSelected w _ channels) = true ↔ (_ && _) = true ∧ _
  simp only [Bool.and_eq_true,split]
  exact and_assoc.symm.trans (and_congr_right fun _ => agree.symm)

end SP1Clean.Export.BootExecution
