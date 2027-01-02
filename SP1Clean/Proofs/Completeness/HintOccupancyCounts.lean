module

public import SP1Clean.Proofs.Completeness.HintOccupancyPopulate

/-! # Exact suffix-lookup funding by persistent pointer

Every tail points either into the public source or to one fresh allocated node. The
entire allocation history supplies each fresh pointer once, while later nodes may
demand its suffix repeatedly. Counts use the original full payload.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy
open Circuit Air.Flat Semantics Semantics.HintQueue Machine FormalModel.Shard TraceGen WriteEffects.Witness

/-- Parent requests in actual allocation order, including repeats. -/
@[expose] def requests (store : Store) (rows : List (WriteAllocation.Step SP1Field)) : List (Receipt SP1Field) :=
  rows.map fun r => receiptAt (storedTotals store) r.node.node.tail

/-- Eligible fresh suffixes indexed by their permanent one-based pointers. -/
def freshReceipts (store : Store) (cut : ℕ) : List (Receipt SP1Field) :=
  (List.range' cut (store.size - cut)).map (fun i => receiptAt (storedTotals store) (Address.ofNat (i+1)))

theorem populated_parents (store : Store) (rows : List (WriteAllocation.Step SP1Field)) :
    (populateSteps store rows).map Step.parent = requests store rows := by
  simp [populateSteps,requests,List.map_map,Function.comp_def,Step.parent,receiptAt]

private theorem in_range {cut size i : ℕ} (member : i ∈ List.range' cut (size-cut)) : cut ≤ i ∧ i < size := by
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp member
  omega

private theorem canonicalFresh {store : Store} (cut : ℕ) (width : store.size < 2^48) :
    (freshReceipts store cut).Nodup ∧ ∀ rec ∈ freshReceipts store cut, cut < Address.toNat rec.pointer := by
  have decode (i : ℕ) (m : i ∈ List.range' cut (store.size-cut)) :
      Address.toNat (Address.ofNat (p := SP1Prime) (i+1)) = i+1 := by
    have inside := (in_range m).2
    exact Address.toNat_ofNat _ (by omega)
  refine ⟨(List.nodup_range' ..).map_on ?_,?_⟩
  · intro a am b bm h
    have same := congrArg (fun rec : Receipt SP1Field => Address.toNat rec.pointer) h
    change Address.toNat (Address.ofNat (a+1) : fields 3 SP1Field) = Address.toNat (Address.ofNat (b+1)) at same
    rw [decode _ am,decode _ bm] at same
    omega
  · intro rec used
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp used
    change cut < Address.toNat (Address.ofNat (i+1) : fields 3 SP1Field)
    rw [decode _ m]
    exact Nat.lt_succ_of_le (in_range m).1

private theorem receiptAt_spec {store : Store} (well : WellFormed store) (ptr : fields 3 SP1Field) (bounded : Address.Bounded ptr)
    {queue : List Bytes} (rep : Represents store (Address.toNat ptr) queue) :
    receiptAt (storedTotals store) ptr = Receipt.encode (Address.toNat ptr) (Occupancy.ofHints queue) := by
  apply congrArg₂ Receipt.mk (Address.ofNat_toNat bounded).symm
  change Totals.encode (((storedTotals store)[Address.toNat ptr]?).getD _) = Totals.encode _
  rw [storedTotals_at well rep]; rfl

private theorem filterMap_matches {A B : Type} (xs : List A) (f : A → Option B) (g : A → B) (h : B → Bool)
    (point : ∀ x ∈ xs, f x = if h (g x) then some (g x) else none) :
    xs.filterMap f = (xs.map g).filter h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have next := ih (fun y m => point y (List.mem_cons_of_mem _ m))
    rw [List.filterMap_cons,point x List.mem_cons_self,List.map_cons,List.filter_cons]
    cases h (g x) <;> simp only [Bool.false_eq_true,↓reduceIte,next]

private theorem incoming_at (hints : List Bytes) (store : Store) (well : WellFormed store)
    (extension : Extends (ofList hints).1 store) (ptr : fields 3 SP1Field) (bounded : Address.Bounded ptr) :
    ((storedTotals (ofList hints).1)[Address.toNat ptr]?).map (Receipt.encode (Address.toNat ptr)) =
      if Address.toNat ptr ≤ hints.length then some (receiptAt (storedTotals store) ptr) else none := by
  split
  next inside =>
    obtain ⟨suffix,src⟩ := (ofList_wellFormed hints).represents (Address.toNat ptr) ((ofList_size hints).symm ▸ inside)
    rw [storedTotals_at (ofList_wellFormed _) src,Option.map_some]
    exact congrArg some (receiptAt_spec well ptr bounded (src.extend extension)).symm
  next outside =>
    obtain ⟨values,built,size,_⟩ := occupancies_of_wellFormed (ofList_wellFormed hints)
    have none : (storedTotals (ofList hints).1)[Address.toNat ptr]? = none := by
      apply Array.getElem?_eq_none_iff.mpr
      simp only [storedTotals,built,Option.getD_some,size,ofList_size]
      omega
    rw [none,Option.map_none]

private def originAt (hints : List Bytes) (ptr : fields 3 SP1Field) : Option (Receipt SP1Field) :=
  let i := Address.toNat ptr
  ((storedTotals (ofList hints).1)[i]?).map (Receipt.encode i)

private theorem incoming_pointers (hints : List Bytes) (ptrs : List (fields 3 SP1Field)) :
    incomingReads hints (ptrs.map Address.toNat) = ptrs.filterMap (originAt hints) := by
  unfold incomingReads
  rw [List.filterMap_map]
  rfl

private def incomingKey (cut : ℕ) (rec : Receipt SP1Field) : Bool := decide (Address.toNat rec.pointer ≤ cut)

private theorem authorized_origin {hints : List Bytes} {store : Store} (well : WellFormed store)
    (extension : Extends (ofList hints).1 store) (ptr : fields 3 SP1Field) (bounded : Address.Bounded ptr) :
    originAt hints ptr = if incomingKey hints.length (receiptAt (storedTotals store) ptr) then some (receiptAt (storedTotals store) ptr) else none := by
  have actual := incoming_at hints store well extension ptr bounded
  have gate : incomingKey hints.length (receiptAt (storedTotals store) ptr) = true ↔ Address.toNat ptr ≤ hints.length := by
    exact decide_eq_true_iff
  split
  next ok => rw [ite_eq_left (gate.mp ok)] at actual; exact actual
  next bad => rw [ite_eq_right (fun h => bad (gate.mpr h))] at actual; exact actual

attribute [local irreducible] incomingReads originAt receiptAt incomingKey storedTotals

private theorem fixed_requests (hints : List Bytes) (store : Store) (well : WellFormed store)
    (extension : Extends (ofList hints).1 store) (ptrs : List (fields 3 SP1Field)) (bounded : ∀ ptr ∈ ptrs, Address.Bounded ptr) :
    incomingReads hints (ptrs.map Address.toNat) =
      (ptrs.map (receiptAt (storedTotals store))).filter (incomingKey hints.length) :=
  (incoming_pointers hints ptrs).trans (filterMap_matches ptrs (originAt hints) (receiptAt (storedTotals store))
    (incomingKey hints.length) (fun ptr found => authorized_origin well extension ptr (bounded ptr found)))

attribute [local semireducible] incomingReads originAt receiptAt incomingKey storedTotals

variable {image : ProgramImage} {src dst : ExecutionSnapshot} {events : List ExecutionEvent}
  (run : AdmissibleExecution (.native SP1Prime) SP1Prime image src dst events) (readers : WriteAllocation.Readers)
  {entries : List Entry} (collected : native? image src events readers = some entries)
  {last : Store × ℕ} (finish : storeAfter? (policy SP1Prime image) image.program src.realize events (ofList src.host.io.hints) = some last)

include run readers collected finish in
/-- The compiler's counted static reads are exactly the requests into the incoming inventory. -/
theorem native_fixed_requests :
    incomingReads src.host.io.hints ((inputs entries).nodes.map fun r => Address.toNat r.node.node.tail) =
      (requests last.1 (inputs entries).nodes).filter (fun r => decide (Address.toNat r.pointer ≤ src.host.io.hints.length)) := by
  obtain ⟨endStore,done,extension,well,_,_⟩ := storeAfter_of_path run.1.2 (ofList_wellFormed _) (ofList_represents _)
  obtain rfl := Option.some.inj (finish.symm.trans done)
  obtain ⟨other,built,_,_,_,_,_,valid⟩ := native_inputs run readers
  obtain rfl := Option.some.inj (collected.symm.trans built)
  have proved := fixed_requests src.host.io.hints last.1 well extension
    ((inputs entries).nodes.map (·.node.node.tail)) (by
      intro ptr member
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp member
      exact (valid.nodes _ m).2.1.2.2.2.2.1.2.1)
  change _ = (requests last.1 (inputs entries).nodes).filter (incomingKey src.host.io.hints.length)
  simpa only [requests,List.map_map,Function.comp_def] using proved

include run readers collected finish in
/-- All actual fresh publishers settle precisely the suffix requests above the incoming frontier. -/
theorem native_fresh_paid :
    let rows := populateSteps last.1 (inputs entries).nodes
    let uses := (requests last.1 (inputs entries).nodes).filter (fun r => decide (src.host.io.hints.length < Address.toNat r.pointer))
    LogUpBalanced (rows.map (fun r => channel.pushedIfValue r.readers r.child) ++ uses.map channel.pulledValue) := by
  intro rows uses
  let initial := src.host.io.hints.length
  let roots := freshReceipts last.1 initial
  have width := (HintQueueReaders.native_store_sizes run finish).1
  obtain ⟨unique,fresh⟩ := canonicalFresh initial width
  obtain ⟨other,built,_,_,_,_,_,valid⟩ := native_inputs run readers
  obtain rfl := Option.some.inj (collected.symm.trans built)
  have inventory := native_node_records run readers collected finish
  rw [ofList_size] at inventory
  have children : ((inputs entries).nodes.map (fun r => receiptAt (storedTotals last.1) r.node.node.pointer)) = roots := by
    have same := congrArg (List.map fun n => receiptAt (storedTotals last.1) (NodeRecord.pointer n)) inventory
    simp only [HintQueueReaders.fresh,HintQueueReaders.nodeAt,List.map_map,Function.comp_def] at same
    exact same
  have cover : ∀ rec ∈ uses, rec ∈ roots := by
    intro rec used
    obtain ⟨m,late⟩ := List.mem_filter.mp used
    obtain ⟨r,real,rfl⟩ := List.mem_map.mp m
    have published := inventory ▸ List.mem_map_of_mem (f := fun s : WriteAllocation.Step SP1Field => s.node.node) real
    obtain ⟨i,inRange,record⟩ := List.mem_map.mp published
    have ends := in_range inRange
    have pointer : Address.toNat r.node.node.pointer = i+1 := by
      rw [← record]
      exact Address.toNat_ofNat _ (by omega)
    have before := (valid.nodes r real).2.1.2.2.2.2.1
    change decide (initial < Address.toNat r.node.node.tail) = true at late
    have lower := of_decide_eq_true late
    have desc := before.2.2.1
    let q := Address.toNat r.node.node.tail
    have key : q-1+1 = q := by dsimp [q]; omega
    refine List.mem_map.mpr ⟨q-1,List.mem_range'_1.mpr ⟨by omega,by omega⟩,?_⟩
    rw [key]
    exact congrArg (receiptAt _) (Address.ofNat_toNat before.2.1)
  have paid := ReaderCounts.unique_balanced channel roots uses unique cover
  have tally (rec) (here : rec ∈ roots) :
      ReaderCounts.byPayload channel uses rec = ReaderCounts.byPayload channel (requests last.1 (inputs entries).nodes) rec := by
    rw [ReaderCounts.byPayload_eq_count,ReaderCounts.byPayload_eq_count]
    exact List.count_filter (decide_eq_true (fresh rec here))
  have pub : rows.map (fun r => channel.pushedIfValue r.readers r.child) =
      roots.map (fun rec => channel.pushedIfValue (ReaderCounts.byPayload channel uses rec : SP1Field) rec) := by
    calc
      _ = ((inputs entries).nodes.map (fun r => receiptAt (storedTotals last.1) r.node.node.pointer)).map
          (fun rec => channel.pushedIfValue (ReaderCounts.byPayload channel (requests last.1 (inputs entries).nodes) rec : SP1Field) rec) := by
          simp only [rows,populateSteps,requests,List.map_map,Function.comp_def,Step.child,receiptAt]
      _ = _ := by
        rw [children]
        apply List.map_congr_left
        intro rec here
        rw [tally rec here]
  rwa [pub]

end SP1Clean.HintNodeOccupancy
