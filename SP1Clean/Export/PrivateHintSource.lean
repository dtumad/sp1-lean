module

public import SP1Clean.Native.Operations.PrivateHintLookup
public import ToClean.Air.WeightedPayloadTable

/-! # Transport between the private source port and the native hint provider

The arithmetic source circuit can replace the verifier-fixed hint-word provider
at its weighted channel interface. A passing private port reconstructs a native
physical table with precisely its balance for every message. Every checked native
source table fits back into the arithmetic port at any sufficient public capacity.
-/

public section

open Clean hiding Table

namespace SP1Clean.HostHintQueue.PrivateSource
open Circuit Air.Flat Semantics Semantics.HintQueue
variable {nodes bytes count : Nat}

/-- Decide the arithmetic source specification on raw fields using its unique
decoded prefix and buffers. The search over words uses only public finite slots. -/
instance sourceDecidable (x : SourcePorts nodes bytes count SP1Field) :
    Decidable ((sourceCircuit nodes bytes count).Spec x) := by
  letI (r : WordRecord SP1Field) : Decidable (Contains x.1 r) := by unfold Contains; infer_instance
  exact decidable_of_iff (Valid x.1 ∧ ∀ e ∈ x.2.toList, e.2 ≠ 0 → Contains x.1 e.1) (sourceCircuit_spec x).symm

private theorem source_valid (xs : List Bytes) :
    ∀ r, (sourceWordInventory (p := SP1Prime) xs).Spec r → ∀ data, wordChannel.Guarantees r data :=
  fun r h _ => (sourceWordTable_sound xs r (sourceWordInventory_spec xs r h)).1

/-- Native source height and the complete finite inventory obey the same guard
used by the existing host compiler. -/
@[expose] def InRange (xs : List Bytes) := xs.length + (xs.map List.length).sum < 2^48

private theorem covered {x : SourcePorts nodes bytes count SP1Field} (ok : (sourceCircuit nodes bytes count).Spec x)
    (bounds : InRange (hints x.1)) :
    ∀ e ∈ x.2.toList, e.2 ≠ 0 → (sourceWordInventory (hints x.1)).Spec e.1 :=
  let ⟨valid, uses⟩ := (sourceCircuit_spec x).mp ok
  fun e he paid => (contains_inventory_iff valid bounds _).mp (uses e he paid)

/-- Rebuild the original SP1 provider from arbitrary field weights without expanding
multiplicities into unit requests. -/
@[expose] def rebuild (x : SourcePorts nodes bytes count SP1Field) (ok : (sourceCircuit nodes bytes count).Spec x)
    (bounds : InRange (hints x.1)) (data : ProverData SP1Field) : Table SP1Field :=
  let xs := hints x.1
  let table := sourceWordInventory (p := SP1Prime) xs
  table.buildPayload wordChannel (by exact source_valid xs) (sourceWord_height_lt_uint64 xs)
    (fun i => (table.weightedCounts x.2.toList (by exact covered ok bounds))[i]) data

/-- A reconstructed table satisfies its full native constraints, has the native
occurrence count and exactly the submitted balance on each word. -/
theorem rebuild_checked (x : SourcePorts nodes bytes count SP1Field) (ok : (sourceCircuit nodes bytes count).Spec x)
    (bounds : InRange (hints x.1)) (data : ProverData SP1Field) :
    let t := rebuild x ok bounds data
    t.component = sourceWord (hints x.1) ∧ t.Constraints ∧ t.Guarantees ∧
      (t.interactionsWith wordChannel.toRaw).length = (sourceWordInventory (p := SP1Prime) (hints x.1)).height ∧
      ∀ key, balanceOf (t.interactionsWith wordChannel.toRaw) key =
        balanceOf (x.2.toList.map fun e => wordChannel.pushedIfValue e.2 e.1) key :=
  ⟨rfl, (sourceWordInventory (hints x.1)).weightedPayload_checked wordChannel (source_valid _) _ _ _ _⟩

/-- Every checked native source produces a passing private port. The honest packing
retains every native occurrence in order, extending the ledger only with zero weights. -/
theorem ofNative_checked (xs : List Bytes) (room : Fits nodes bytes xs)
    (physical : Table SP1Field) (same : physical.component = sourceWord xs) (checked : physical.Constraints)
    (space : physical.table.length ≤ count) :
    let x : SourcePorts nodes bytes count SP1Field := (pack nodes bytes xs, StaticTable.packPorts WordRecord count physical)
    (sourceCircuit nodes bytes count).Spec x ∧
      ∀ key, balanceOf (x.2.toList.map fun e => wordChannel.pushedIfValue e.2 e.1) key =
        balanceOf (physical.interactionsWith wordChannel.toRaw) key := by
  intro x
  obtain ⟨members,balance⟩ := (sourceWordInventory xs).packPorts_checked wordChannel (source_valid xs)
    (sourceWord_height_lt_uint64 xs) physical same checked space
  refine ⟨(sourceCircuit_spec x).mpr ⟨valid_pack room,?_⟩,balance⟩
  intro e present paid
  have member := sourceWordInventory_spec xs e.1 (members e present paid)
  have small := ((sourceWordTable_spec xs e.1).mp member).1
  apply (contains_table_iff (valid_pack room) (by rwa [hints_pack room]) _).mpr
  rwa [hints_pack room]

end SP1Clean.HostHintQueue.PrivateSource
