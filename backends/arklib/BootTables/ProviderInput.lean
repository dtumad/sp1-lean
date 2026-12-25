/-
Authors: Devon Tuma
-/
module

public import BootTables.Provider

/-! # Physical inputs to the public boot providers

The block at a public index has the corresponding public capacity. Read its mask
and original rows once, even when a provider shares several auxiliary columns
with another block. No constraints or canonical encoding are needed for this read.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables

open Air.Flat Air.Flat.SlotEnsemble Semantics FormalModel BootExecution
open NativeShard.SpatialReads.Payload CleanArkLib.TableSystem

attribute [local irreducible] assembly

/-- A provider's exact view of the shared assignment. The rows include unused capacity. -/
structure ProviderInput (m : Nat) where
  mask : Vector SP1Field m
  rows : List (Array SP1Field)

namespace ProviderInput

variable (blocks : List (Block SP1Field)) (pos : Nat) (cells : Array SP1Field)
  {m : Nat} (cap : (blocks.map Block.capacity)[pos]? = some m)

private def atBlock (b : Block SP1Field) (cells : Array SP1Field) : ProviderInput b.capacity :=
  let x := eval (Environment.fromArray cells (.empty SP1Field)) b.input
  ⟨x.1, x.2.toList.map Vector.toArray⟩

private def read : ProviderInput m :=
  let b := blocks[pos]'(by
    have some := List.getElem?_eq_some_iff.mp cap
    simpa using some.choose)
  have eq : b.capacity = m := by
    obtain ⟨h, h'⟩ := List.getElem?_eq_some_iff.mp cap
    simpa using h'
  eq ▸ atBlock b cells

private theorem read_iff (test : Nat → List SP1Field → List (Array SP1Field) → Prop) :
    Slots.Provider blocks pos cells test ↔
      test m (read blocks pos cells cap).mask.toList (read blocks pos cells cap).rows := by
  obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp cap
  have lt : pos < blocks.length := by simpa using h
  rw [List.getElem_map] at eq
  subst m
  simp only [Slots.Provider, List.getElem?_eq_getElem lt, Option.some.injEq, exists_eq_left']
  rfl

end ProviderInput

variable (c : BootClaim) (caps : Vector Nat 130) (pos : Nat) (lt : pos < 130) (cells : Array SP1Field)
include lt in
private theorem capacity_at :
    let ctx := context c [] (c.boot [])
    ((blocks (assembly ctx) (capacities ctx caps)).map Block.capacity)[pos]? = some caps[pos] := by
  dsimp only
  rw [blocks_capacities]
  simp [capacities, lt]

/-- The provider's arity and index are public, even when its data are private. -/
def providerInput (pos : Nat) (lt : pos < 130) (cells : Array SP1Field) : ProviderInput caps[pos] :=
  ProviderInput.read _ pos cells (capacity_at c caps pos lt)

theorem publicProvider_iff (pos : Nat) (lt : pos < 130) (cells : Array SP1Field)
    (test : Nat → List SP1Field → List (Array SP1Field) → Prop) :
    publicProvider c caps pos cells test ↔
      let p := providerInput c caps pos lt cells
      test caps[pos] p.mask.toList p.rows :=
  ProviderInput.read_iff _ pos cells (capacity_at c caps pos lt) test

end SP1Clean.Export.BootTables
