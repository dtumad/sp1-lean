module

public import CleanArkLib.Wiring
public import SP1Clean.Export.BootSnapshotOrder
public import SP1Clean.Native.Operations.HintQueueSnapshot
public import SP1Clean.Native.Operations.HintOccupancySource
public import SP1Clean.Native.Operations.HintQueueSource
public import SP1Clean.Native.Operations.HintQueueWordSource
public import SP1Clean.Native.Operations.WriteStreamSource
public import SP1Clean.Native.Operations.WriteBlockSource

/-! # Row circuits shared by the public and opened provider installations

The fixed prefix of a provider can change without changing the equation
on the eligibility flag or the message emitted at its supplied weight.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.ProviderWiring
open Air.Flat Circuit Semantics Gadgets
open CleanArkLib.TableSystem.Wiring

section Static

variable {R : TypeMap} [ProvableType R] {a b : StaticTable SP1Field R}
    {ha : a.height < UInt64.size} {hb : b.height < UInt64.size}

/-- Multiplicity is the only private input of the static provider. -/
theorem membership (name : a.name = b.name) :
    Row (a.component ha) (b.component hb) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [Component.constraints_eq, Component.constraints_eq]
    simp only [Component.rowOperations, StaticTable.component, StaticTable.provider, circuit_norm]
    rfl
  rw [Component.interactions_eq, Component.interactions_eq]
  simp only [Same, Component.rowOperations, StaticTable.component, StaticTable.provider, circuit_norm,
    List.map_cons, List.map_nil, site, StaticTable.channel, name]
  rfl

/-- The installed target channel fixes the arithmetic for a payload table. -/
theorem payload (ch : Channel SP1Field R)
    (va : ∀ r, a.Spec r → ∀ data, ch.Guarantees r data)
    (vb : ∀ r, b.Spec r → ∀ data, ch.Guarantees r data) :
    Row (a.payloadComponent ch va ha) (b.payloadComponent ch vb hb) :=
  ⟨rfl, rfl, rfl⟩

end Static

theorem nodes (xs ys : List Bytes) : Row (HostHintQueue.source (p := SP1Prime) xs)
    (HostHintQueue.source ys) := payload _ _ _

theorem words (xs ys : List Bytes) : Row (HostHintQueue.sourceWord (p := SP1Prime) xs)
    (HostHintQueue.sourceWord ys) := payload _ _ _

theorem suffix (xs ys : List Bytes) : Row (HintNodeOccupancy.source (p := SP1Prime) xs)
    (HintNodeOccupancy.source ys) := payload _ _ _

theorem streams (s t u v : HostState) : Row (WriteEffects.streamComponent (p := SP1Prime) s t)
    (WriteEffects.streamComponent u v) := payload _ _ _

theorem blocks (s t u v : HostState) : Row (WriteEffects.blockComponent (p := SP1Prime) s t)
    (WriteEffects.blockComponent u v) := payload _ _ _

/-- The single constant in the snapshot circuit checks the representable
word count. A bounded tape always has a representable count. -/
theorem snapshot (xs ys : List Bytes) (x : ByteChunks.cost xs < SP1Prime)
    (y : ByteChunks.cost ys < SP1Prime) :
    Row (HostHintSnapshot.component (p := SP1Prime) xs) (HostHintSnapshot.component ys) := by
  refine ⟨rfl, ?_, ?_⟩
  case refine_2 =>
    rw [Component.interactions_eq, Component.interactions_eq]
    let r : Var HostHintSnapshot.Inputs SP1Field := varFromOffset HostHintSnapshot.Inputs 0
    change Same ((HostHintSnapshot.main xs r).operations (size HostHintSnapshot.Inputs)).interactions
      ((HostHintSnapshot.main ys r).operations (size HostHintSnapshot.Inputs)).interactions
    simp only [Same, HostHintSnapshot.main, circuit_norm]
  rw [Component.constraints_eq, Component.constraints_eq]
  let r : Var HostHintSnapshot.Inputs SP1Field := varFromOffset HostHintSnapshot.Inputs 0
  change ((HostHintSnapshot.main xs r).operations (size HostHintSnapshot.Inputs)).constraints =
    ((HostHintSnapshot.main ys r).operations (size HostHintSnapshot.Inputs)).constraints
  simp only [HostHintSnapshot.main, BootSnapshotOrder.fits_of_cost xs x,
    BootSnapshotOrder.fits_of_cost ys y, circuit_norm]

end SP1Clean.Export.BootTables.ProviderWiring
