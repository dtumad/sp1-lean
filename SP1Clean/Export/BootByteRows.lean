import SP1Clean.Export.BootInstructionRows

/-! # Installed Byte and Range rows in the bounded boot verifier

Each of the six Byte components and seventeen Range components has a public row
verifier. Its private block opens the physical table, including zero-count padding.
-/

namespace SP1Clean.Export.BootByteRows
open Circuit Air.Flat Semantics FormalModel Soundness Machine BootExecution NativeShard.SpatialReads
open BoundaryPayload
private abbrev Fp := ZMod SP1Prime

/-- The original paid provider in physical order, starting at position 32. -/
def component (j : Fin 23) : Component Fp :=
  ByteProviderDemand.component (WriteByteProviderInstallation.provider j)

private theorem untouched : ∀ j : Fin 23, (WriteSourceRegistry.sourceAt (32 + j.val)).isNone = true ∧
    (Payload.atPosition (32 + j.val)).isNone = true := by decide

attribute [local irreducible] NativeShard.SpatialReads.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources Payload.assembly

private theorem registered (ctx : InstalledAssembly.Context) (j : Fin 23) :
    (Payload.assembly ctx).tables[32+j.val]? = some (component j) := by
  let i := 32 + j.val
  have bounds : 32 ≤ i ∧ i < 55 := by dsimp [i]; omega
  obtain ⟨source,payload⟩ := untouched j
  have src := WriteByteProviderInstallation.registered ctx.image ctx.source ctx.target
    (HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints) j
  have installed : (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target
      (HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints)).tables[i]? = some (component j) := by
    rw [WriteSourceRegistry.tables_eq,List.getElem?_mapIdx]
    change Option.map _ ((WriteSourceRegistry.base _ _ _ _).tables[32+j.val]?) = _
    rw [src,Option.map_some]
    simp only [WriteSourceRegistry.decorate,Option.isNone_iff_eq_none.mp source,Option.elim_none,i]
    rfl
  rw [Payload.retained_component ctx (i := i) (by omega) (by omega) (by omega) (by omega) _ installed]
  change some ((Payload.atPosition (32+j.val)).elim (component j) (Payload.publisher ctx)) = _
  rw [Option.isNone_iff_eq_none.mp payload]
  rfl

/-- Typed reference to the same provider for every choice of private hints and endpoint. -/
def slot (ctx : InstalledAssembly.Context) (j : Fin 23) :
    TableSlot (Payload.assembly ctx).tables (component j) := TableSlot.ofGetElem? (registered ctx j)

/-- One Clean assertion with an independently chosen public row capacity for each provider. -/
def circuit (capacity : Fin 23 → Nat) := TableRegistry.circuit component capacity (List.finRange 23)

/-- Every occupied provider row is checked, with the same equations as the installed table. -/
theorem witness_iff (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx))
    (capacity : Fin 23 → Nat) (room : ∀ j, ((slot ctx j).table w).length ≤ capacity j) :
    (circuit capacity).Spec (TableRegistry.pack component capacity (List.finRange 23)
      fun j => ((slot ctx j).table w).table) ↔ ∀ j, ((slot ctx j).table w).Constraints := by
  refine (TableRegistry.pack_iff component capacity (List.finRange 23) (fun j => (slot ctx j).table w)
    (fun j _ => (slot ctx j).table_component w) (fun j _ => room j)
    (fun j _ => Payload.lookupFree ctx _ (EnsembleWitness.component_mem_tables_of_mem ((slot ctx j).table_mem w)))).trans ?_
  simp

private theorem distinct_instructions : ∀ j : Fin 23,
    (InstructionChipId.all.any fun id => (BootInstructionRows.component id).circuit.name == (component j).circuit.name) = false := by
  decide

private theorem selected (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) (j : Fin 23) :
    BootInstructionRows.remaining ctx w ((slot ctx j).table w).component.circuit.name = true := by
  rw [BootInstructionRows.remaining_eq,(slot ctx j).table_component w,distinct_instructions]
  let name := (component j).circuit.name
  change ((BootReaderRows.remaining name && !([(hintNodeSlot ctx).table w,(hintSourceSlot ctx).table w,
    (hintSuffixSlot ctx).table w,(targetMemorySlot ctx false).table w,(targetMemorySlot ctx true).table w] : List (Table Fp)).any
      (fun t => t.component.circuit.name == name)) && true) = true
  simp only [Bool.and_true,List.any_cons,List.any_nil]
  rw [(hintNodeSlot ctx).table_component w,(hintSourceSlot ctx).table_component w,(hintSuffixSlot ctx).table_component w,
    (targetMemorySlot ctx false).table_component w,(targetMemorySlot ctx true).table_component w]
  fin_cases j <;> rfl

/-- Native local predicates left after checking the 23 Byte and Range tables in Clean. -/
def remaining (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) :=
  EnsembleCheck.exceptTables (BootInstructionRows.remaining ctx w) ((List.finRange 23).map fun j => (slot ctx j).table w)

/-- At capacities that fit the submitted rows, the native checker can delegate all 23 local
predicates while retaining every original channel occurrence, balance and height bound. -/
theorem checkRows_iff (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (Payload.assembly (context c hs target))) (capacity : Fin 23 → Nat)
    (room : ∀ j, ((slot (context c hs target) j).table w).length ≤ capacity j) (channels : String → Bool) :
    let ctx := context c hs target
    checkRowsSelected c hs target w (BootInstructionRows.remaining ctx w) channels = true ↔
      checkRowsSelected c hs target w (remaining ctx w) channels = true ∧
        (circuit capacity).Spec (TableRegistry.pack component capacity (List.finRange 23) fun j => ((slot ctx j).table w).table) := by
  intro ctx
  exact checkRowsSelected_registry c hs target w component _ capacity (slot ctx) (BootInstructionRows.remaining ctx w)
    channels (fun j _ => selected ctx w j) (fun j _ => room j)

end SP1Clean.Export.BootByteRows
