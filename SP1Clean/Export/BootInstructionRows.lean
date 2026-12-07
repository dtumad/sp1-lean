import SP1Clean.Export.BootProviderRows
import ToClean.Air.TableRegistry

/-! # Public row verifiers for the ordinary RISC-V instruction registry

The complete assembly decorates memory instructions with extra publications. Every
ordinary family nevertheless has one physical component independent of the private
boot endpoint and host queue. Its bounded Clean row assertion can therefore be fixed
before the prover supplies its physical rows.
-/

namespace SP1Clean.Export.BootInstructionRows
open Circuit Air.Flat Semantics FormalModel Soundness Machine BootExecution NativeShard.SpatialReads
open BoundaryPayload
private abbrev Fp := ZMod SP1Prime

/-- The installed instruction, including the RAM publication on memory families. -/
def component (id : InstructionChipId) : Component Fp :=
  if port : id ∈ RamSources.instructions then RamSources.component (.ordinary id port)
  else WriteSourceRegistry.publisher (.ordinary id)

attribute [local irreducible] NativeShard.SpatialReads.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources Payload.assembly

private theorem registered (ctx : InstalledAssembly.Context) (id : InstructionChipId) :
    (Payload.assembly ctx).tables[WriteSourceRegistry.position (.ordinary id)]? = some (component id) := by
  let i := WriteSourceRegistry.position (.ordinary id)
  have small : InstructionChipId.all.idxOf id < 25 := List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all id)
  have bounds : 7 ≤ i ∧ i < 32 := by change 7 ≤ 7 + _ ∧ 7 + _ < 32; omega
  have src := WriteSourceRegistry.publisher_at ctx.image ctx.source ctx.target (HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints) (.ordinary id)
  have spatial := spatial_component_at ctx ⟨i,by omega⟩ (by change 3 ≤ i; omega)
  have base : (NativeShard.SpatialReads.assembly ctx).tables[i]? = some (WriteSourceRegistry.publisher (.ordinary id)) :=
    spatial.trans src
  have old : (Payload.prior ctx).tables[i]? = some (WriteSourceRegistry.publisher (.ordinary id)) := by
    rw [Payload.retains ctx (by omega)]
    change (((((HostResources.base ctx).tables.set 106 _) ++ _).set 63 _)[i]?) = _
    rw [List.getElem?_set_ne (by omega),List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; omega),
      List.getElem?_set_ne (by omega)]
    change ((((NativeShard.SpatialReads.assembly ctx).tables.set 6 _ ++ _)[i]?)) = _
    rw [List.getElem?_append_left (by rw [List.length_set,NativeShard.SpatialReads.table_count]; omega),
      List.getElem?_set_ne (by omega),base]
  change (Payload.assembly ctx).tables[i]? = _
  rw [(Payload.appended ctx).tables]
  change (((Payload.prior ctx).tables.mapIdx (Payload.decorate ctx) ++ Payload.extra ctx)[i]?) = _
  rw [List.getElem?_append_left (by rw [List.length_mapIdx,HintPeaks.table_count]; omega),
    List.getElem?_mapIdx,old,Option.map_some]
  cases id <;> rfl

/-- Typed reference into the final 130-table registry for any ordinary instruction. -/
def slot (ctx : InstalledAssembly.Context) (id : InstructionChipId) :
    TableSlot (Payload.assembly ctx).tables (component id) := TableSlot.ofGetElem? (registered ctx id)

/-- One arithmetic assertion for all 25 physical families at their individual public heights. -/
def circuit (capacity : InstructionChipId → Nat) := TableRegistry.circuit component capacity InstructionChipId.all

/-- Check precisely the submitted local rows of every ordinary family. Occupied padding
keeps its physical cells. The statement holds for any complete assembled witness that fits. -/
theorem witness_iff (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx))
    (capacity : InstructionChipId → Nat) (room : ∀ id, ((slot ctx id).table w).length ≤ capacity id) :
    let cells := fun id => ((slot ctx id).table w).table
    (circuit capacity).Spec (TableRegistry.pack component capacity InstructionChipId.all cells) ↔
      ∀ id, ((slot ctx id).table w).Constraints := by
  intro cells
  refine (TableRegistry.pack_iff component capacity InstructionChipId.all (fun id => (slot ctx id).table w)
    (fun id _ => (slot ctx id).table_component w) (fun id _ => room id)
    (fun id _ => Payload.lookupFree ctx _ (EnsembleWitness.component_mem_tables_of_mem ((slot ctx id).table_mem w)))).trans ?_
  exact ⟨fun checked id => checked id (InstructionChipId.mem_all id),fun checked id _ => checked id⟩

private def tables (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) : List (Table Fp) :=
  InstructionChipId.all.map fun id => (slot ctx id).table w

private theorem selected (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx))
    (id : InstructionChipId) : BootProviderRows.remaining ctx w ((slot ctx id).table w).component.circuit.name = true := by
  let name := ((slot ctx id).table w).component.circuit.name
  change (BootReaderRows.remaining name && !([(hintNodeSlot ctx).table w,(hintSourceSlot ctx).table w,
    (hintSuffixSlot ctx).table w,(targetMemorySlot ctx false).table w,(targetMemorySlot ctx true).table w] : List (Table Fp)).any
      (fun t => t.component.circuit.name == name)) = true
  simp only [name,List.any_cons,List.any_nil]
  rw [(slot ctx id).table_component w,(hintNodeSlot ctx).table_component w,(hintSourceSlot ctx).table_component w,
    (hintSuffixSlot ctx).table_component w,(targetMemorySlot ctx false).table_component w,(targetMemorySlot ctx true).table_component w]
  cases id <;> rfl

/-- The 98 native local predicates after delegating all ordinary instruction families. -/
def remaining (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) :=
  EnsembleCheck.exceptTables (BootProviderRows.remaining ctx w) (tables ctx w)

/-- Split the ordinary instruction predicates from the existing boot verifier without
changing any header, table height, occurrence bound or selected channel balance. -/
theorem checkRows_iff (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (Payload.assembly (context c hs target))) (capacity : InstructionChipId → Nat)
    (room : ∀ id, ((slot (context c hs target) id).table w).length ≤ capacity id) (channels : String → Bool) :
    let ctx := context c hs target
    let cells := fun id => ((slot ctx id).table w).table
    checkRowsSelected c hs target w (BootProviderRows.remaining ctx w) channels = true ↔
      checkRowsSelected c hs target w (remaining ctx w) channels = true ∧
        (circuit capacity).Spec (TableRegistry.pack component capacity InstructionChipId.all cells) := by
  intro ctx cells
  have split := (Payload.description ctx).checkSelected_splitTables w (BootProviderRows.remaining ctx w) channels (tables ctx w)
    (by intro t mem; obtain ⟨id,_,rfl⟩ := List.mem_map.mp mem; exact (slot ctx id).table_mem w)
    (by intro t mem; obtain ⟨id,_,rfl⟩ := List.mem_map.mp mem; exact selected ctx w id)
  have each : (∀ t ∈ tables ctx w, t.Constraints) ↔ ∀ id, ((slot ctx id).table w).Constraints := by
    simp only [tables,List.forall_mem_map,InstructionChipId.mem_all,true_implies]
  rw [each] at split
  change (_ && (Payload.description ctx).checkSelected w _ channels) = true ↔ (_ && _) = true ∧ _
  simp only [Bool.and_eq_true,split]
  exact and_assoc.symm.trans (and_congr_right fun _ => (witness_iff ctx w capacity room).symm)

end SP1Clean.Export.BootInstructionRows
