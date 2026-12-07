import SP1Clean.Export.BootInstructionCapacity
import SP1Clean.Export.BootByteCapacity

/-! # Instruction and lookup-provider tables in the boot proof

A single physical registry supplies the component, row position and public height of
each arithmetic block. Its slots refer to the same tables used by the native ledgers.
-/

namespace SP1Clean.Export.BootTableRows
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime

/-- A family of ordinary instruction rows or one of the native Byte/Range providers. -/
inductive Family where
  | instruction (id : InstructionChipId)
  | byteProvider (j : Fin 23)

/-- The contiguous physical window at positions 7 through 54. -/
def families : List Family :=
  InstructionChipId.all.map .instruction ++ (List.finRange 23).map .byteProvider

theorem mem_families (f : Family) : f ∈ families := by
  cases f <;> simp [families,InstructionChipId.mem_all]

/-- The original installed component, including any additional publications. -/
def component : Family → Component Fp
  | .instruction id => BootInstructionRows.component id
  | .byteProvider j => BootByteRows.component j

/-- Typed position in the complete assembly at any choice of private endpoint. -/
def slot (ctx : InstalledAssembly.Context) : (f : Family) → TableSlot (Payload.assembly ctx).tables (component f)
  | .instruction id => BootInstructionRows.slot ctx id
  | .byteProvider j => BootByteRows.slot ctx j

/-- Position in the opening before its first reconstructed provider. -/
def position : Family → Fin 86
  | .instruction id => ⟨WriteSourceRegistry.position (.ordinary id),by
      have small : InstructionChipId.all.idxOf id < 25 := List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all id)
      change 7 + InstructionChipId.all.idxOf id < 86
      omega⟩
  | .byteProvider j => ⟨32 + j.val,by omega⟩

theorem slot_position (ctx : InstalledAssembly.Context) (f : Family) : (slot ctx f).index.val = (position f).val := by
  cases f <;> rfl

/-- Public capacities for the release theorem. -/
def releaseCapacity (c : BootClaim) : Family → Nat
  | .instruction _ => WitnessGeneration.demandHeight c.limits.events
  | .byteProvider j => BootByteRows.releaseHeight j

theorem compiled_opening_fits {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) (f : Family) :
    ((slot (context c w.hints w.native.target) f).table w.rows).length ≤ releaseCapacity c f := by
  cases f with
  | instruction id => exact BootInstructionRows.compiled_opening_fits preset built id
  | byteProvider j => exact BootByteRows.compiled_opening_fits preset built j

/-- Local predicates that still require native verification at the chosen physical slots. -/
def remaining (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) (ids : List Family := families) :=
  EnsembleCheck.exceptTables (BootProviderRows.remaining ctx w) (ids.map fun f => (slot ctx f).table w)

/-- The native boot verifier can delegate the entire window to one Clean assertion,
retaining its public header, occurrence bounds and selected channel balances. -/
theorem checkRows_iff (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (Payload.assembly (context c hs target))) (capacity : Family → Nat)
    (room : ∀ f, ((slot (context c hs target) f).table w).length ≤ capacity f) (channels : String → Bool) :
    let ctx := context c hs target
    checkRowsSelected c hs target w (BootProviderRows.remaining ctx w) channels = true ↔
      checkRowsSelected c hs target w (remaining ctx w) channels = true ∧
        (TableRegistry.circuit component capacity families).Spec
          (TableRegistry.pack component capacity families fun f => ((slot ctx f).table w).table) := by
  intro ctx
  apply checkRowsSelected_registry c hs target w component families capacity (slot ctx)
    (BootProviderRows.remaining ctx w) channels _ (fun f _ => room f)
  intro f _
  cases f with
  | instruction id => exact BootInstructionRows.selected ctx w id
  | byteProvider j => exact BootByteRows.selected ctx w j

end SP1Clean.Export.BootTableRows
