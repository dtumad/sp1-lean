import SP1Clean.Export.BootPhysicalRegistry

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
  have installed := Payload.retained_component ctx (i := i) (by omega) (by omega) (by omega) (by omega) _ src
  change (Payload.assembly ctx).tables[i]? = _
  rw [installed]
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

/-- The previously delegated instruction names are fixed by the registered components. -/
theorem remaining_eq (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) (name : String) :
    remaining ctx w name = (BootProviderRows.remaining ctx w name &&
      !(InstructionChipId.all.any fun id => (component id).circuit.name == name)) := by
  simp only [remaining,EnsembleCheck.exceptTables,tables,List.any_map,Function.comp_def]
  have same : (fun id => ((slot ctx id).table w).component.circuit.name == name) =
      (fun id => (component id).circuit.name == name) := by
    funext id
    rw [(slot ctx id).table_component w]
  rw [same]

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
  exact checkRowsSelected_registry c hs target w component InstructionChipId.all capacity (slot ctx)
    (BootProviderRows.remaining ctx w) channels (fun id _ => selected ctx w id) (fun id _ => room id)

end SP1Clean.Export.BootInstructionRows
