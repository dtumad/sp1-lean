module

import BootTables.ReaderWiring
import SP1Clean.Export.BootRegistry
public import SP1Clean.Export.BootRetained
public import BootTables.ProviderWiring
import SP1Clean.Export.BootHintSource
import SP1Clean.Export.BootSlotCapacity
import SP1Clean.Export.BootSlotStreams

/-! # Public arithmetic of the nonterminal boot rows

Two assemblies of the same image can expose different semantic predicates.
The eight providers replace fixed data and two readers consult the new
memory predicates. Their gate lists and ordered arithmetic occurrences
agree. The three terminals have separate endpoint projections.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Stable
open Circuit Air.Flat Gadgets Semantics FormalModel Soundness Machine BootExecution
open NativeShard.SpatialReads.Payload
open CleanArkLib.TableSystem.Wiring

/-- Only these rows take terminal values from outside the block. -/
@[expose] def terminals : List Nat := [109,112,129]

/-- The same-row comparison handles these roles via their individual providers. -/
@[expose] def providers : List Nat := [86,87,94,95,96,97,105,108,110,123]

attribute [local irreducible] assembly

private theorem lookup {ts : List (Component SP1Field)} {a : Component SP1Field} (slot : TableSlot ts a) :
    ts[slot.index.val]? = some a :=
  (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)

private theorem memory (s t : MemorySnapshot) (ram : Bool) :
    Row ((TraceGen.MixedTargetMemory.targetMembers s ram).component
      (TraceGen.MixedTargetMemory.targetMembers_fit s ram))
      ((TraceGen.MixedTargetMemory.targetMembers t ram).component
      (TraceGen.MixedTargetMemory.targetMembers_fit t ram)) := by
  cases ram <;> apply ProviderWiring.membership <;> rfl

private def PairAt (ctx other : InstalledAssembly.Context) (i : Nat) : Prop :=
  ∀ {a b : Component SP1Field}, (assembly ctx).tables[i]? = some a →
    (assembly other).tables[i]? = some b → Row a b

private theorem transport {ctx other : InstalledAssembly.Context} {i : Nat} {a b : Component SP1Field}
    (hit : (assembly ctx).tables[i]? = some a)
    (ref : (assembly other).tables[i]? = some b) (same : Row a b) : PairAt ctx other i := by
  intro x y hx hy
  cases Option.some.inj (hit.symm.trans hx)
  cases Option.some.inj (ref.symm.trans hy)
  exact same

variable (ctx other : InstalledAssembly.Context)

private theorem nodes : PairAt ctx other 86 :=
  transport (i := 86) (lookup (hintNodeSlot ctx)) (lookup (hintNodeSlot other)) (ProviderWiring.nodes ..)

private theorem words : PairAt ctx other 87 :=
  transport (i := 87) (lookup (hintSourceSlot ctx)) (lookup (hintSourceSlot other)) (ProviderWiring.words ..)

private theorem registerReader : PairAt ctx other 94 :=
  transport (i := 94) (lookup (targetCheckSlot ctx false)) (lookup (targetCheckSlot other false)) (ReaderWiring.readers ..)

private theorem memoryReader : PairAt ctx other 95 :=
  transport (i := 95) (lookup (targetCheckSlot ctx true)) (lookup (targetCheckSlot other true)) (ReaderWiring.readers ..)

private theorem registers : PairAt ctx other 96 :=
  transport (i := 96) (lookup (targetMemorySlot ctx false)) (lookup (targetMemorySlot other false)) (memory ..)

private theorem ram : PairAt ctx other 97 :=
  transport (i := 97) (lookup (targetMemorySlot ctx true)) (lookup (targetMemorySlot other true)) (memory ..)

private theorem suffix : PairAt ctx other 123 :=
  transport (i := 123) (lookup (hintSuffixSlot ctx)) (lookup (hintSuffixSlot other)) (ProviderWiring.suffix ..)

private theorem provider_at
    (small : ByteChunks.cost ctx.target.host.io.hints < SP1Prime)
    (small' : ByteChunks.cost other.target.host.io.hints < SP1Prime)
    {i : Nat} (selected : i ∈ providers) : PairAt ctx other i := by
  simp only [providers, List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nodes ctx other
  · exact words ctx other
  · exact registerReader ctx other
  · exact memoryReader ctx other
  · exact registers ctx other
  · exact ram ctx other
  · exact transport (SlotCapacity.streamAt ctx) (SlotCapacity.streamAt other) (ProviderWiring.streams ..)
  · exact transport (SlotCapacity.outgoingAt ctx) (SlotCapacity.outgoingAt other)
      (ProviderWiring.snapshot _ _ small small')
  · exact transport (SlotCapacity.blocksAt ctx) (SlotCapacity.blocksAt other) (ProviderWiring.blocks ..)
  · exact suffix ctx other

/-- The reference boot uses only public hints for both queues. Its endpoint need
not be reachable. -/
theorem row (c : BootClaim) (hs : List Bytes) (t : ExecutionSnapshot)
    (small : ByteChunks.cost t.host.io.hints < SP1Prime)
    (pre : ByteChunks.cost c.publicInputs.hints < SP1Prime)
    {i : Nat} {a b : Component SP1Field} (ordinary : i ∉ terminals)
    (hit : (assembly (context c hs t)).tables[i]? = some a)
    (ref : (assembly (context c [] (c.boot []))).tables[i]? = some b) : Row a b := by
  by_cases selected : i ∈ providers
  · refine provider_at _ _ small ?_ selected hit ref
    change ByteChunks.cost (c.publicInputs.hints ++ []) < SP1Prime
    rwa [List.append_nil]
  · have outside : i ∉ Retained.replaced := by
      have partition : Retained.replaced.Perm (providers ++ terminals) := by decide
      rw [partition.mem_iff, List.mem_append]
      exact not_or_intro selected ordinary
    have same := Retained.table_eq c hs t (Registry.pc_name _ _ rfl) (Registry.host_names _ _ rfl) outside
    rw [hit, ref] at same
    cases Option.some.inj same
    exact Row.refl _

end SP1Clean.Export.BootTables.Stable
