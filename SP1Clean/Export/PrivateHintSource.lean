import SP1Clean.Native.Operations.PrivateHintLookup
import ToClean.Air.WeightedPayloadTable

/-! # Transport between the private source port and the native hint provider

The arithmetic source circuit can replace the verifier-fixed hint-word provider
at its weighted channel interface. A passing private port reconstructs a native
physical table with precisely its balance for every message. Every checked native
source table fits back into the arithmetic port at any sufficient public capacity.
-/

namespace SP1Clean.HostHintQueue.PrivateSource
open Circuit Air.Flat Semantics Semantics.HintQueue
private abbrev Fp := ZMod SP1Prime
variable {nodes bytes count : Nat}

/-- Decide the arithmetic source specification on raw fields using its unique
decoded prefix and buffers. The search over words uses only public finite slots. -/
instance sourceDecidable (x : SourcePorts nodes bytes count Fp) :
    Decidable ((sourceCircuit nodes bytes count).Spec x) := by
  let q := x.1
  let xs := hints q
  let mask := xs.length ≤ nodes ∧ ∀ i : Fin nodes, q.1[i] = if i.val < xs.length then 1 else 0
  let canonical := ∀ i : Fin nodes, (Gadgets.ByteBuffer.opened q.2[i]).length ≤ bytes ∧
    q.2[i] = Gadgets.ByteBuffer.pack bytes (Gadgets.ByteBuffer.opened q.2[i])
  have decode : Valid q ↔ mask ∧ canonical :=
    ⟨fun h => ⟨flags h,h.buffer⟩, fun ⟨m,b⟩ => ⟨⟨xs.length,m.1,m.2⟩,fun i => ⟨_,(b i).1,(b i).2⟩⟩⟩
  letI (r : WordRecord Fp) : Decidable (Contains q r) := by unfold Contains; infer_instance
  letI : Decidable mask := by dsimp only [mask]; infer_instance
  letI : Decidable canonical := by dsimp only [canonical]; infer_instance
  exact decidable_of_iff ((mask ∧ canonical) ∧ ∀ e ∈ x.2.toList, e.2 ≠ 0 → Contains q e.1)
    ((sourceCircuit_spec x).trans (and_congr_left fun _ => decode)).symm

private theorem source_valid (xs : List Bytes) :
    ∀ r, (sourceWordInventory (p := SP1Prime) xs).Spec r → ∀ data, wordChannel.Guarantees r data :=
  fun r h _ => (sourceWordTable_sound xs r (sourceWordInventory_spec xs r h)).1

/-- Native source height and the complete finite inventory obey the same guard
used by the existing host compiler. -/
def InRange (xs : List Bytes) := xs.length + (xs.map List.length).sum < 2^48

private theorem covered {x : SourcePorts nodes bytes count Fp} (ok : (sourceCircuit nodes bytes count).Spec x)
    (bounds : InRange (hints x.1)) :
    ∀ e ∈ x.2.toList, e.2 ≠ 0 → (sourceWordInventory (hints x.1)).Spec e.1 :=
  let ⟨valid, uses⟩ := (sourceCircuit_spec x).mp ok
  fun e he paid => (contains_inventory_iff valid bounds _).mp (uses e he paid)

/-- Rebuild the original SP1 provider from arbitrary field weights without expanding
multiplicities into unit requests. -/
def rebuild (x : SourcePorts nodes bytes count Fp) (ok : (sourceCircuit nodes bytes count).Spec x)
    (bounds : InRange (hints x.1)) (data : ProverData Fp) : Table Fp :=
  let xs := hints x.1
  let table := sourceWordInventory (p := SP1Prime) xs
  table.buildPayload wordChannel (source_valid xs) (sourceWord_height_lt_uint64 xs)
    (fun i => (table.weightedCounts x.2.toList (covered ok bounds))[i]) data

/-- A reconstructed table satisfies its full native constraints, has the native
occurrence count and exactly the submitted balance on each word. -/
theorem rebuild_checked (x : SourcePorts nodes bytes count Fp) (ok : (sourceCircuit nodes bytes count).Spec x)
    (bounds : InRange (hints x.1)) (data : ProverData Fp) :
    let t := rebuild x ok bounds data
    t.component = sourceWord (hints x.1) ∧ t.Constraints ∧ t.Guarantees ∧
      (t.interactionsWith wordChannel.toRaw).length = (sourceWordInventory (p := SP1Prime) (hints x.1)).height ∧
      ∀ key, balanceOf (t.interactionsWith wordChannel.toRaw) key =
        balanceOf (x.2.toList.map fun e => wordChannel.emittedValue e.2 e.1) key :=
  ⟨rfl, (sourceWordInventory (hints x.1)).weightedPayload_checked wordChannel (source_valid _) _ _ _ _⟩

/-- Pad the ordered native publication list to the public port allocation. -/
def padPorts (count : Nat) (ports : List (WeightedWord Fp)) : Vector (WeightedWord Fp) count :=
  Vector.ofFn fun i => ports[i.val]?.getD (0,0)

private theorem padPorts_list (ports : List (WeightedWord Fp)) (fits : ports.length ≤ count) :
    (padPorts count ports).toList = ports ++ List.replicate (count - ports.length) (0,0) := by
  apply List.ext_getElem
  · simp; omega
  · intro i _ hi
    by_cases h : i < ports.length <;> simp [padPorts, List.getElem_append, h]

/-- Every checked native source produces a passing private port. The honest packing
retains every native occurrence in order, extending the ledger only with zero weights. -/
theorem ofNative_checked (xs : List Bytes) (room : Fits nodes bytes xs)
    (physical : Table Fp) (same : physical.component = sourceWord xs) (checked : physical.Constraints)
    (space : physical.table.length ≤ count) :
    let x : SourcePorts nodes bytes count Fp := (pack nodes bytes xs, padPorts count (StaticTable.payloadPorts WordRecord physical))
    (sourceCircuit nodes bytes count).Spec x ∧
      ∀ key, balanceOf (x.2.toList.map fun e => wordChannel.emittedValue e.2 e.1) key =
        balanceOf (physical.interactionsWith wordChannel.toRaw) key := by
  intro x
  have native := (sourceWordInventory xs).payloadPorts_checked wordChannel (source_valid xs)
    (sourceWord_height_lt_uint64 xs) physical same checked
  have toList := padPorts_list (StaticTable.payloadPorts WordRecord physical)
    (by simpa [StaticTable.payloadPorts] using space)
  have fields : x.2.toList = _ := toList
  constructor
  · rw [sourceCircuit_spec]
    refine ⟨valid_pack room, ?_⟩
    intro e he paid
    rw [fields] at he
    rcases List.mem_append.mp he with source | padding
    · have mem := sourceWordInventory_spec xs e.1 (native.1 e source paid)
      have short := ((sourceWordTable_spec xs e.1).mp mem).1
      apply (contains_table_iff (valid_pack room) (by rwa [hints_pack room]) _).mpr
      rwa [hints_pack room]
    · obtain rfl := List.eq_of_mem_replicate padding
      exact (paid rfl).elim
  · intro key
    rw [fields, List.map_append, balanceOf_append, native.2, List.map_replicate]
    have zero (n : Nat) : balanceOf (List.replicate n (wordChannel.emittedValue (0 : Fp) (0 : WordRecord Fp))) key = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, balanceOf_cons, ih]
        split <;> rfl
    simp only [zero, add_zero]

end SP1Clean.HostHintQueue.PrivateSource
