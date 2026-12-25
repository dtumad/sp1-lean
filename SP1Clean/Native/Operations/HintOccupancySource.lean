module

public import SP1Clean.Native.Operations.HintNodeOccupancy
public import ToClean.Air.StaticProvider
public import SP1Clean.Semantics.Host.HintQueueSuffix

/-! # Authenticated suffix occupancy in the canonical incoming hint queue

The preprocessed source has one immutable row per pointer, including zero. Its two
totals come from the forward traversal of the public persistent store. A pointer
may serve many allocations, each reading the same original suffix.
-/

public section

open Clean hiding Table

namespace SP1Clean.HintNodeOccupancy
open Circuit Air.Flat Semantics Semantics.HintQueue

/-- A root pointer and the count and byte sum of its live suffix. -/
structure Receipt (F : Type) where
  /-- Zero is the empty root. Other pointers are the original one-based allocation indices. -/
  pointer : fields 3 F
  /-- Unpadded occupancy of the entire suffix reached from this pointer. -/
  totals : Totals F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Receipt

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The three field-limb tuples are canonical 48-bit encodings. -/
@[expose] def Receipt.Bounded (r : Receipt (ZMod p)) : Prop :=
  Address.Bounded r.pointer ∧ Address.Bounded r.totals.count ∧ Address.Bounded r.totals.bytes

/-- This receipt denotes the actual queue at its pointer in a particular historical store. -/
@[expose] def Receipt.Binds (r : Receipt (ZMod p)) (store : Store) : Prop :=
  ∃ suffix, Represents store (Address.toNat r.pointer) suffix ∧ r.totals.value = Occupancy.ofHints suffix

/-- Lookup shared by verifier-fixed incoming roots and subsequent checked allocations. -/
@[expose] def channel : Channel (ZMod p) Receipt where
  name := "sp1.native.hint_suffix_occupancy"
  Guarantees r _ := r.Bounded

/-- The canonical receipt for a root with known natural occupancy. -/
@[expose] def Receipt.encode (i : ℕ) (v : Occupancy) : Receipt (ZMod p) := ⟨Address.ofNat i,Totals.encode v⟩

/-- One forward pass over the persistent store supplies both source and allocation receipts. -/
@[expose] def storedTotals (store : Store) : Array Occupancy := (occupancies store).getD #[]

private theorem source_values (hints : List Bytes) :
    (storedTotals (ofList hints).1).size = hints.length + 1 ∧
      ∀ i suffix, Represents (ofList hints).1 i suffix →
        (storedTotals (ofList hints).1)[i]? = some (Occupancy.ofHints suffix) := by
  obtain ⟨values,built,size,atRoot⟩ := occupancies_of_wellFormed (ofList_wellFormed hints)
  simpa only [storedTotals,built,Option.getD_some,ofList_size] using And.intro size atRoot

/-- Every suffix of this input can be encoded without truncation. -/
@[expose] def SourceEncodable (hints : List Bytes) : Prop :=
  hints.length < 2^48 ∧ (hints.map List.length).sum < 2^48

instance (hints : List Bytes) : Decidable (SourceEncodable hints) := inferInstanceAs (Decidable (_ ∧ _))

/-- Tabulate the source in pointer order. Out-of-range source data does not wrap to another root. -/
def sourceRows (hints : List Bytes) : List (Receipt (ZMod p)) :=
  if SourceEncodable hints then
    let values := storedTotals (ofList hints).1
    List.ofFn fun i : Fin values.size => Receipt.encode i.val values[i.val]
  else []

omit [Fact p.Prime] [Fact (2^17 < p)] in
/-- The native provider enumerates the empty root followed by suffixes in increasing pointer order. -/
theorem sourceRows_eq_suffixes {xs : List Bytes} (fits : SourceEncodable xs) :
    sourceRows (p := p) xs = List.ofFn fun i : Fin (xs.length + 1) =>
      Receipt.encode i.val (Occupancy.ofHints (suffixAt xs i.val)) := by
  rw [sourceRows, ite_eq_left fits]
  obtain ⟨size,atRoot⟩ := source_values xs
  apply List.ext_getElem
  · simp [size]
  · intro i hi _
    simp only [List.length_ofFn] at hi
    have rep := represents_suffixAt xs i (by omega)
    have got := (Array.getElem?_eq_some_iff.mp (atRoot _ _ rep)).2
    simp only [List.getElem_ofFn, got]

/-- Verifier-fixed root totals, with independent dynamic multiplicities. -/
@[expose, irreducible] def sourceTable (hints : List Bytes) : StaticTable (ZMod p) Receipt :=
  StaticTable.ofRows "sp1.native.hint_suffix_source" (sourceRows hints)

omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem source_spec (hints : List Bytes) (r : Receipt (ZMod p)) :
    (sourceTable hints).Spec r ↔ SourceEncodable hints ∧
      ∃ i : Fin (storedTotals (ofList hints).1).size, Receipt.encode i.val (storedTotals (ofList hints).1)[i.val] = r := by
  simp [sourceTable,StaticTable.ofRows,sourceRows]

private theorem suffix_widths {hints suffix : List Bytes} {i : ℕ} (fits : SourceEncodable hints)
    (rep : Represents (ofList hints).1 i suffix) :
    suffix.length < 2^48 ∧ (suffix.map List.length).sum < 2^48 := by
  let limits := { ResourceLimits.native SP1Prime with liveHints := hints.length, liveHintBytes := (hints.map List.length).sum }
  have input : QueueFits limits hints := ⟨le_rfl,le_rfl⟩
  have bounded := (ofList_fits_iff limits hints).mpr input i suffix rep
  exact ⟨bounded.1.trans_lt fits.1,bounded.2.trans_lt fits.2⟩

/-- Every eligible source row authenticates exactly its represented total, including at pointer zero. -/
theorem source_sound (hints : List Bytes) (r : Receipt (ZMod p)) (allowed : (sourceTable hints).Spec r) :
    r.Bounded ∧ r.Binds (ofList hints).1 := by
  obtain ⟨fits,i,rfl⟩ := (source_spec hints r).mp allowed
  obtain ⟨size,atRoot⟩ := source_values hints
  have hi := i.isLt
  have within : i.val ≤ (ofList hints).1.size := by rw [ofList_size]; omega
  obtain ⟨suffix,rep⟩ := (ofList_wellFormed hints).represents i.val within
  have actual := (Array.getElem?_eq_some_iff.mp (atRoot _ _ rep)).2
  have widths := suffix_widths fits rep
  have pointer : i.val < 2^48 := Nat.lt_of_le_of_lt (ofList_size hints ▸ within) fits.1
  refine ⟨⟨Address.bounded_ofNat _,Address.bounded_ofNat _,Address.bounded_ofNat _⟩,suffix,?_,?_⟩
  · simpa only [Receipt.encode,Address.toNat_ofNat _ pointer] using rep
  · simp only [Receipt.encode,actual,Totals.value,Totals.encode,Occupancy.ofHints,
      Address.toNat_ofNat _ widths.1,Address.toNat_ofNat _ widths.2]

omit [Fact p.Prime] [Fact (2^17 < p)] in
/-- Every genuine incoming suffix, including the empty suffix, has an eligible lookup row. -/
theorem source_complete {hints suffix : List Bytes} (fits : SourceEncodable hints) {i : ℕ}
    (rep : Represents (ofList hints).1 i suffix) :
    (sourceTable hints).Spec (Receipt.encode (p := p) i (Occupancy.ofHints suffix)) := by
  have atRoot := (source_values hints).2
  obtain ⟨hi,same⟩ := Array.getElem?_eq_some_iff.mp (atRoot i suffix rep)
  exact (source_spec hints _).mpr ⟨fits,⟨i,hi⟩,congrArg (Receipt.encode i) same⟩

/-- Counter requests from every allocation whose parent was already present at the start.
Repeated parent pointers remain repeated requests to the same eligible fixed row. -/
@[expose] def incomingReads (hints : List Bytes) (parents : List ℕ) : List (Receipt (ZMod p)) :=
  let values := storedTotals (ofList hints).1
  parents.filterMap fun i => values[i]?.map (Receipt.encode i)

omit [Fact p.Prime] [Fact (2^17 < p)] in
/-- The fixed table covers each incoming request in the compiler's original list. -/
theorem incomingReads_covered {hints : List Bytes} (fits : SourceEncodable hints) (parents : List ℕ) :
    ∀ r ∈ incomingReads (p := p) hints parents, (sourceTable hints).Spec r := by
  intro r member
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp member
  obtain ⟨v,atRoot,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨hi,same⟩ := Array.getElem?_eq_some_iff.mp atRoot
  exact (source_spec hints _).mpr ⟨fits,⟨i,hi⟩,congrArg (Receipt.encode i) same⟩

omit [Fact p.Prime] [Fact (2^17 < p)] in
/-- Physical capacity includes the empty root and every power-of-two padding row. -/
theorem source_height_bound (hints : List Bytes) :
    (sourceTable (p := p) hints).height < 2 * (hints.length + 1) ∧
    (sourceTable (p := p) hints).height < UInt64.size := by
  have height := (sourceTable (p := p) hints).height_lt_double
  have count : (sourceTable (p := p) hints).length = (if SourceEncodable hints then hints.length + 1 else 0) := by
    simp only [sourceTable,StaticTable.ofRows,sourceRows]
    split <;> simp only [List.length_ofFn,List.length_nil,(source_values hints).1]
  rw [count] at height
  split at height <;> rename_i fits
  · have bound := fits.1
    norm_num [UInt64.size] at *
    omega
  · norm_num [UInt64.size] at *
    omega

/-- The fixed circuit publishes only genuine encoded suffix totals. -/
@[expose] def source (hints : List Bytes) : Component (ZMod p) :=
  (sourceTable hints).payloadComponent channel (fun r member _ => (source_sound hints r member).1)
    (source_height_bound hints).2

/-- Soundness uses the actual fixed columns and constraints of this table. -/
theorem source_authenticates (hints : List Bytes) (table : Table (ZMod p))
    (same : table.component = source hints) (checked : table.Constraints) :
    table.Authenticates channel (fun r => r.Bounded ∧ r.Binds (ofList hints).1) :=
  ((sourceTable hints).payload_authenticates channel _ (source_height_bound hints).2 table same checked).mono
    (source_sound hints)

end SP1Clean.HintNodeOccupancy
