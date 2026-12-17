module

public import SP1Clean.Proofs.Operations.HintOccupancyInduction
public import SP1Clean.Proofs.Completeness.HintQueueFundedAllocations
import SP1Clean.Soundness.HintAllocationStore
import SP1Clean.Proofs.Completeness.HintQueuePublishedHistory

/-! # Constructing suffix totals at chronological native WRITE allocations

The final persistent store retains each intermediate prepend and its earlier tail.
A single forward pass computes both totals at each permanent pointer. The original
ordered allocator rows supply the tickets, and their parent pointers supply the
actual lookup multiplicities.
-/

public section

namespace SP1Clean.HintNodeOccupancy
open Air.Flat Circuit Semantics Semantics.HintQueue Machine FormalModel.Shard TraceGen WriteEffects.Witness

/-- A forward evaluation over all original pointers, shared by every fresh row. -/
@[expose] def storedTotals (store : Store) : Array Occupancy := (occupancies store).getD #[]

/-- Represented roots have the exact canonical values in the shared array. -/
theorem storedTotals_at {store : Store} (well : WellFormed store) {i : ℕ} {queue : List Bytes}
    (rep : Represents store i queue) : (storedTotals store)[i]? = some (Occupancy.ofHints queue) := by
  obtain ⟨values,built,_,known⟩ := occupancies_of_wellFormed well
  simpa only [storedTotals,built,Option.getD_some] using known i queue rep

private def atPointer (values : Array Occupancy) (ptr : fields 3 SP1Field) : Totals SP1Field :=
  Totals.encode ((values[Address.toNat ptr]?).getD ⟨0,0⟩)

/-- An occupancy lookup at the unmodified three pointer cells of the original node. -/
def receiptAt (values : Array Occupancy) (ptr : fields 3 SP1Field) : Receipt SP1Field := ⟨ptr,atPointer values ptr⟩

/-- Populate real allocator tickets and tally repeated requests by their full typed payload. -/
def populateSteps (store : Store) (allocations : List (WriteAllocation.Step SP1Field)) : List (Step SP1Field) :=
  let values := storedTotals store
  let parents := allocations.map (fun r => receiptAt values r.node.node.tail)
  let counts := ReaderCounts.byPayload channel parents
  allocations.map fun r =>
    let child := receiptAt values r.node.node.pointer
    ⟨r.node.node,atPointer values r.node.node.tail,child.totals,(counts child : SP1Field)⟩

/-- All tickets remain in the original physical order regardless of the actual fanout. -/
theorem populateSteps_tickets (store : Store) (allocations : List (WriteAllocation.Step SP1Field)) :
    (populateSteps store allocations).map Step.node = allocations.map (·.node.node) := by
  simp [populateSteps,List.map_map,Function.comp_def]

/-- Every active physical allocator row is exactly the canonical record for a fresh
permanent index, including all nodes of one hook response. -/
theorem native_node_records {image : ProgramImage} {src dst : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image src dst events) (readers : WriteAllocation.Readers)
    {entries : List Entry} (collected : native? image src events readers = some entries) {last : Store × ℕ}
    (finish : storeAfter? (policy SP1Prime image) image.program src.realize events (ofList src.host.io.hints) = some last) :
    ((inputs entries).nodes.map (·.node.node)) =
      (HintQueueReaders.fresh last.1 (ofList src.host.io.hints).1.size).nodes := by
  have order := congrArg (List.map (fun s : Publication => s.node.2)) (native_publication_range run readers collected finish)
  simp only [inputs,List.map_map,Function.comp_def,HintQueueReaders.fresh,storedPublication,publication] at order ⊢
  exact order

private theorem good_step {limits : ResourceLimits} (native : limits.LE (.native SP1Prime))
    (store : Store) (well : WellFormed store) (fits : StoreFits limits store)
    (r : WriteAllocation.Step SP1Field) (valid : r.Valid) {i : ℕ} (inside : i < store.size) (width : store.size < 2^48)
    (record : r.node.node = HintQueueReaders.nodeAt store i) (readers : SP1Field) :
    (⟨r.node.node,atPointer (storedTotals store) r.node.node.tail,atPointer (storedTotals store) r.node.node.pointer,readers⟩ : Step SP1Field).Valid limits := by
  let node := store[i]
  have read : node? store (i+1) = some node := Array.getElem?_eq_getElem inside
  have descending := well _ _ read
  have enc : r.node.node = NodeRecord.encode (i+1) node := by simpa only [HintQueueReaders.nodeAt,read,Option.getD_some] using record
  have pointer : Address.toNat r.node.node.pointer = i+1 := enc ▸ Address.toNat_ofNat _ (by omega)
  have tail : Address.toNat r.node.node.tail = node.tail := enc ▸ Address.toNat_ofNat _ (by omega)
  obtain ⟨suffix,parent⟩ := well.represents node.tail (by omega)
  have child : Represents store (i+1) (node.bytes :: suffix) := .cons read descending parent
  have cap := fits _ _ child
  have lenWidth : node.bytes.length < 2^64 := by
    have bound := cap.2.trans native.2.2.2.2.2.2.1
    change node.bytes.length + _ ≤ SP1Prime-1 at bound
    have max : SP1Prime < 2^64 := by decide
    omega
  have encoded := WriteAllocation.length_bits valid
  rw [enc] at encoded
  change Word.toBitVec64 (Semantics.bitVecToWord (BitVec.ofNat 64 node.bytes.length)) = _ at encoded
  rw [Semantics.toBitVec64_bitVecToWord] at encoded
  have eq := congrArg BitVec.toNat encoded
  have lenSmall := Address.toNat_lt (step_length_bounded valid)
  have lenWidth' : Address.toNat r.length < 2^64 := by omega
  have length : Address.toNat r.length = node.bytes.length := by
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lenWidth,Nat.mod_eq_of_lt lenWidth'] using eq.symm
  have par : atPointer (storedTotals store) r.node.node.tail = Totals.encode (Occupancy.ofHints suffix) := by
    simp only [atPointer,tail,storedTotals_at well parent,Option.getD_some]
  have next : atPointer (storedTotals store) r.node.node.pointer = Totals.encode (Occupancy.ofHints (node.bytes :: suffix)) := by
    simp only [atPointer,pointer,storedTotals_at well child,Option.getD_some]
  have actual := ofHints_native native r valid node.bytes suffix length cap
  change Address.Bounded r.node.node.pointer ∧ _ ∧ _
  rw [par,next]
  exact ⟨valid.2.1.2.2.2.2.1.1,⟨valid.2.1.2.2.2.2.1.2.1,Address.bounded_ofNat _,Address.bounded_ofNat _⟩,actual⟩

/-- Constructively checked row inputs for both real live limits over the whole native tape. -/
theorem native_steps_valid {limits : ResourceLimits} {image : ProgramImage} {src dst : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image src dst events)
    (native : limits.LE (.native SP1Prime)) (readers : WriteAllocation.Readers)
    {entries : List Entry} (collected : native? image src events readers = some entries) {last : Store × ℕ}
    (finish : storeAfter? (policy SP1Prime image) image.program src.realize events (ofList src.host.io.hints) = some last) :
    ∀ r ∈ populateSteps last.1 (inputs entries).nodes, r.Valid limits := by
  have released := run.mono native
  obtain ⟨endStore,done,_,well,_,_⟩ := storeAfter_of_path run.1.2 (ofList_wellFormed _) (ofList_represents _)
  obtain rfl := Option.some.inj (finish.symm.trans done)
  have fits : StoreFits limits last.1 := (canonical_store_fits_iff run.1.2 finish).mpr
    ⟨⟨run.2.2.2.1 .liveHints,run.2.2.2.1 .liveHintBytes⟩,run.2.2.1 .liveHints,run.2.2.1 .liveHintBytes⟩
  have width := (HintQueueReaders.native_store_sizes released finish).1
  obtain ⟨other,built,_,_,_,_,_,correct⟩ := native_inputs released readers
  obtain rfl := Option.some.inj (collected.symm.trans built)
  intro row appeared
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp appeared
  have written := (native_node_records released readers collected finish) ▸ List.mem_map_of_mem (f := fun s : WriteAllocation.Step SP1Field => s.node.node) used
  obtain ⟨i,index,record⟩ := List.mem_map.mp written
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp index
  apply good_step native _ well fits r (correct.nodes _ used) (by omega : i < last.1.size) width record.symm

end SP1Clean.HintNodeOccupancy
