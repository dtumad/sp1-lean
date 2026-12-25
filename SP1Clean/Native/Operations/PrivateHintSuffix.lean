module

public import SP1Clean.Native.Operations.PrivateHintNodes
public import SP1Clean.Native.Operations.HintOccupancySource

/-! # Incoming suffix occupancy from the private FIFO

The source store has a known shape. Pointer zero denotes the empty suffix, and
pointer `i+1` extends pointer `i` with buffer `i`. One nonwrapping three-limb
addition per public node slot authenticates its byte total. Buffer occupancy
gates its length, so even nonempty data in a vacant node contributes zero.
-/

public section

open Clean

namespace SP1Clean.HostHintQueue.PrivateSource.Suffix
open Circuit Gadgets Air.Flat Semantics Semantics.HintQueue HintNodeOccupancy

/-- Encode a natural address for a consumer that range-checks its limbs. Values beyond
the address space use a limb that fails the same range check. -/
private def lengthEncoding (k : Nat) : fields 3 SP1Field :=
  if k < 2^48 then Address.ofNat k else #v[0,0,65536]

private theorem bounded_lengthEncoding (k : Nat) : Address.Bounded (lengthEncoding k) ↔ k < 2^48 := by
  unfold lengthEncoding
  split
  next ok => exact ⟨fun _ => ok,fun _ => Address.bounded_ofNat k⟩
  next bad =>
    refine ⟨fun h => ?_,fun h => (bad h).elim⟩
    have fail := h 2
    exact False.elim ((by decide : ¬ ((65536 : SP1Field).val < 2^16)) fail)

@[simp] private theorem lengthEncoding_zero : lengthEncoding 0 = Address.ofNat 0 := rfl

/-- Inclusive byte totals in increasing immutable pointer order. The root is implicit. -/
abbrev TotalsAt (nodes : Nat) := ProvableVector (fields 3) nodes

/-- The shared private queue and its proposed intermediate byte totals. -/
abbrev State (nodes bytes : Nat) := ProvablePair (Input nodes bytes) (TotalsAt nodes)

variable {n b : Nat}

/-- Natural sum at a physical boundary of the initial persistent store. -/
@[expose] def byteTotal (xs : List Bytes) (k : Nat) := ((xs.reverse.take k).map List.length).sum

private def increment (xs : List Bytes) (i : Nat) := (xs.reverse[i]?.getD []).length

private theorem byteTotal_succ (xs : List Bytes) (i : Nat) :
    byteTotal xs (i+1) = byteTotal xs i + increment xs i := by
  by_cases h : i < xs.reverse.length
  · simp [byteTotal,increment,List.take_succ_eq_append_getElem h,List.getElem?_eq_getElem h]
  · simp only [byteTotal,increment,List.take_of_length_le (by omega : xs.reverse.length ≤ i+1),
      List.take_of_length_le (by omega : xs.reverse.length ≤ i),List.getElem?_eq_none (by omega : xs.reverse.length ≤ i),
      Option.getD_none,List.length_nil,Nat.add_zero]

private theorem byteTotal_le (xs : List Bytes) (i : Nat) : byteTotal xs i ≤ (xs.map List.length).sum := by
  have split := congrArg (fun ys : List Bytes => (ys.map List.length).sum) (List.take_append_drop i xs.reverse)
  simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse] at split
  unfold byteTotal
  omega

/-- The implicit zero at pointer zero, followed by the supplied totals. -/
@[expose] def atRoot {R : Type} [Zero R] (ts : TotalsAt n R) (i : Fin (n+1)) : Vector R 3 :=
  Fin.cases (Vector.replicate 3 0) (fun j => ts[j.val]) i

/-- Evaluation commutes with adjoining the fixed zero root. -/
theorem eval_atRoot (env : Environment SP1Field) (ts : Var (TotalsAt n) SP1Field) (i : Fin (n+1)) :
    eval env (atRoot ts i) = atRoot (eval env ts) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [atRoot,circuit_norm]
  · exact getElem_eval_vector (α := fields 3) env ts j.val j.isLt

/-- Encoded length of an occupied buffer, with the zero increment for a vacant slot. -/
def lengthAt {R : Type} [Mul R] (select : (Nat → SP1Field) → Vector R b → R)
    (q : Input n b R) (i : Fin n) : Vector R 3 :=
  Vector.ofFn fun j : Fin 3 => q.1[i.val] * select (fun k => (lengthEncoding k)[j]) q.2[i.val].1

private theorem eval_lengthAt (env : Environment SP1Field) (q : Var (Input n b) SP1Field) (i : Fin n) :
    eval env (lengthAt PrefixMask.selectExpr q i) = lengthAt PrefixMask.select (eval env q) i := by
  have buf := congrArg Prod.fst (getElem_eval_vector (α := ByteBuffer.Input b) env q.2 i.val i.isLt)
  simp only [circuit_norm] at buf
  ext j hj
  simp only [ProvableType.Clean.getElem_eval_fields,lengthAt,Vector.getElem_ofFn,circuit_norm,PrefixMask.eval_selectExpr,buf]

private theorem lengthAt_eq {q : Input n b SP1Field} (valid : Valid q) (i : Fin n) :
    lengthAt PrefixMask.select q i = lengthEncoding (increment (hints q) i.val) := by
  have mask := (flags valid).2 i
  obtain ⟨xs,room,packed⟩ := valid.2 i
  change q.2[i.val] = ByteBuffer.pack b xs at packed
  change q.1[i.val] = _ at mask
  by_cases live : i.val < (hints q).length
  · have h : i.val < (hints q).reverse.length := by simpa using live
    have actual : (hints q).reverse[i.val] = ByteBuffer.opened q.2[i.val] := by simp [hints]
    rw [packed,ByteBuffer.opened_pack (by decide) room] at actual
    ext j hj
    simp only [lengthAt,Vector.getElem_ofFn,mask,live,↓reduceIte,one_mul,increment,List.getElem?_eq_getElem h,
      Option.getD_some,actual,packed]
    exact PrefixMask.select_eq _ _ room (fun k => by simp [ByteBuffer.pack])
  · have large : (hints q).reverse.length ≤ i.val := by simpa using Nat.le_of_not_gt live
    ext j hj
    simp only [lengthAt,Vector.getElem_ofFn,mask,live,↓reduceIte,zero_mul,increment,List.getElem?_eq_none large,
      Option.getD_none,List.length_nil,lengthEncoding_zero,Address.ofNat_zero]
    simp

/-- One addition of a decoded hint length to the preceding running total. -/
def step {R : Type} [Zero R] [Mul R] (select : (Nat → SP1Field) → Vector R b → R)
    (i : Fin n) (s : State n b R) : AddressSum.Inputs R :=
  ⟨atRoot s.2 i.castSucc,lengthAt select s.1 i,s.2[i.val]⟩

private def stepCircuit (b : Nat) (i : Fin n) : FormalAssertion SP1Field (State n b) :=
  AddressSum.circuit.contramap (step PrefixMask.selectExpr i) (step PrefixMask.select i) (fun env x => by
    rw [ProvableStruct.Clean.eval_eq_eval]
    simp only [step,circuit_norm,AddressSum.Inputs.mk.injEq]
    exact ⟨eval_atRoot env x.2 _,by simpa only [circuit_norm] using eval_lengthAt env x.1 i⟩)

/-- Check the queue's node and byte masks and all nonwrapping byte-prefix sums. -/
def scan (nodes bytes : Nat) : FormalAssertion SP1Field (State nodes bytes) :=
  ((circuit nodes bytes).contramap (J := State nodes bytes) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    (FormalAssertion.all (List.ofFn (stepCircuit (n := nodes) bytes)))

/-- Checking a scan verifies the prefix masks and one accumulator equation per node. -/
theorem scan_spec (s : State n b SP1Field) : (scan n b).Spec s ↔
    Valid s.1 ∧ ∀ i : Fin n, AddressSum.Spec (step PrefixMask.select i s) := by
  simp only [scan,FormalAssertion.conjunction,FormalAssertion.contramap,FormalAssertion.all_spec,
    List.forall_mem_ofFn_iff,stepCircuit,AddressSum.circuit,circuit]

/-- The queue and arithmetic steps check all of their input conditions directly. -/
theorem scan_assumptions (s : State n b SP1Field) : (scan n b).Assumptions s := by
  refine ⟨trivial,(FormalAssertion.all_assumptions ..).mpr ?_⟩
  simp only [List.forall_mem_ofFn_iff]
  intro i
  trivial

/-- Canonical encoder for the prefix cells, extending the last total through vacant slots. -/
@[expose] def packTotals (n : Nat) (xs : List Bytes) : TotalsAt n SP1Field :=
  Vector.ofFn fun i => Address.ofNat (byteTotal xs (i.val + 1))

private theorem atRoot_packTotals (xs : List Bytes) (i : Fin (n+1)) :
    atRoot (packTotals n xs) i = Address.ofNat (byteTotal xs i.val) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [atRoot,byteTotal,Address.ofNat]
    rfl
  · simp [atRoot,packTotals]

private theorem increment_small {xs : List Bytes} (fits : SourceEncodable xs) (k : Nat) :
    increment xs k < 2^48 := by
  have bound := (byteTotal_le xs (k+1)).trans_lt fits.2
  rw [byteTotal_succ] at bound
  omega

private theorem scan_at (s : State n b SP1Field) (ok : (scan n b).Spec s)
    (k : Fin (n+1)) :
    Address.Bounded (atRoot s.2 k) ∧ Address.toNat (atRoot s.2 k) = byteTotal (hints s.1) k.val := by
  obtain ⟨valid,steps⟩ := (scan_spec s).mp ok
  induction k using Fin.induction with
  | zero =>
    have zero : atRoot s.2 0 = Address.ofNat (p := SP1Prime) 0 := by simp [atRoot,Address.ofNat]; rfl
    rw [zero, Address.toNat_ofNat _ (by decide : 0 < 2^48)]
    exact ⟨Address.bounded_ofNat _, by simp [byteTotal]⟩
  | succ i ih =>
    have small : increment (hints s.1) i.val < 2^48 := by
      have checked := (steps i).2.1
      change Address.Bounded (lengthAt PrefixMask.select s.1 i) at checked
      rwa [lengthAt_eq valid,bounded_lengthEncoding] at checked
    have add := (steps i).2.2
    change Address.Bounded s.2[i.val] ∧ Address.toNat s.2[i.val] =
      Address.toNat (atRoot s.2 i.castSucc) + Address.toNat (lengthAt PrefixMask.select s.1 i) at add
    change Address.Bounded s.2[i.val] ∧ Address.toNat s.2[i.val] = byteTotal (hints s.1) (i.val+1)
    rw [byteTotal_succ,lengthAt_eq valid,lengthEncoding,ite_eq_left small,Address.toNat_ofNat _ small,ih.2] at *
    exact add

/-- The final checked byte total counts the actual FIFO at every public allocation. -/
theorem scan_total (s : State n b SP1Field) (ok : (scan n b).Spec s) :
    Address.Bounded (atRoot s.2 (Fin.last n)) ∧
    Address.toNat (atRoot s.2 (Fin.last n)) = ((hints s.1).map List.length).sum := by
  have room := (flags ((scan_spec s).mp ok).1).1
  simpa only [Fin.val_last,byteTotal,List.take_of_length_le (by simpa using room :
      (hints s.1).reverse.length ≤ n),List.map_reverse,List.sum_reverse] using scan_at s ok (Fin.last n)

/-- The last checked sum bounds the total byte count, including when the allocation
is larger than the address space. -/
theorem encodable_of_scan (s : State n b SP1Field) (nodes : (hints s.1).length < 2^48)
    (ok : (scan n b).Spec s) : SourceEncodable (hints s.1) := by
  obtain ⟨bounded,actual⟩ := scan_total s ok
  exact ⟨nodes,actual ▸ Address.toNat_lt bounded⟩

/-- In the native source domain the raw assertion uniquely determines all prefix totals. -/
theorem scan_iff (s : State n b SP1Field) (fits : SourceEncodable (hints s.1)) :
    (scan n b).Spec s ↔ Valid s.1 ∧ s.2 = packTotals n (hints s.1) := by
  constructor
  · intro ok
    refine ⟨((scan_spec s).mp ok).1, ?_⟩
    apply Vector.ext
    intro i hi
    let j : Fin n := ⟨i,hi⟩
    obtain ⟨bounded,same⟩ := scan_at s ok j.succ
    simpa only [packTotals,Vector.getElem_ofFn,atRoot,Fin.cases_succ,Fin.val_succ,j] using
      (Address.ofNat_toNat bounded).symm.trans (congrArg (Address.ofNat (p := SP1Prime)) same)
  · rintro ⟨valid,packed⟩
    apply (scan_spec s).mpr
    refine ⟨valid, fun i => ?_⟩
    change AddressSum.Spec ⟨atRoot s.2 i.castSucc,lengthAt PrefixMask.select s.1 i,s.2[i.val]⟩
    rw [packed,atRoot_packTotals,lengthAt_eq valid,lengthEncoding,ite_eq_left (increment_small fits _)]
    simp only [packTotals,Vector.getElem_ofFn,Fin.val_castSucc,byteTotal_succ (hints s.1) i.val]
    apply AddressSum.spec_ofNat
    rw [← byteTotal_succ]
    exact (byteTotal_le ..).trans_lt fits.2

/-- Run the same finite arithmetic checks as the source assertion. -/
instance scanDecidable (s : State n b SP1Field) : Decidable ((scan n b).Spec s) := by
  letI (i : Fin n) : Decidable (AddressSum.Spec (step PrefixMask.select i s)) := by
    unfold AddressSum.Spec Address.Bounded
    infer_instance
  exact decidable_of_iff _ (scan_spec s).symm

/-- Receipt at a public pointer, using the checked byte total on those same fields. -/
@[expose] def receipt {R : Type} [Zero R] (embed : SP1Field → R) (ts : TotalsAt n R) (i : Fin (n+1)) : Receipt R :=
  let pointer := (Address.ofNat (p := SP1Prime) i.val).map embed
  ⟨pointer,⟨pointer,atRoot ts i⟩⟩

/-- Physical source inventory before the native table adds its padding and counts. -/
@[expose] def inventory (s : State n b SP1Field) : List (Receipt SP1Field) :=
  (List.ofFn (receipt id s.2)).take (PrefixMask.length s.1.1 + 1)

/-- The arithmetic scan reproduces every original provider row in the same order. -/
theorem inventory_eq (s : State n b SP1Field) (fits : SourceEncodable (hints s.1)) (ok : (scan n b).Spec s) :
    inventory s = HintNodeOccupancy.sourceRows (hints s.1) := by
  obtain ⟨valid,packed⟩ := (scan_iff s fits).mp ok
  have bound := (flags valid).1
  have count := PrefixMask.count_eq _ bound (flags valid).2
  rw [sourceRows_eq_suffixes fits]
  apply List.ext_getElem
  · simpa [inventory,count] using bound
  · intro i _ right
    simp only [List.length_ofFn] at right
    have live : i ≤ (hints s.1).length := by omega
    simp only [inventory,List.getElem_take,List.getElem_ofFn,receipt,packed,atRoot_packTotals,
      Vector.map_id_fun,id_eq,Receipt.encode,Totals.encode,Occupancy.ofHints,suffixAt,List.length_reverse,
      List.length_take,Nat.min_eq_left live,List.map_reverse,List.sum_reverse,byteTotal]

/-- Reuse the static table's original fixed-column, count and duplicate handling. -/
@[expose] def table (s : State n b SP1Field) : StaticTable SP1Field Receipt :=
  StaticTable.ofRows "sp1.native.hint_suffix_source" (inventory s)

/-- Installing the checked receipts preserves the native static table exactly. -/
theorem table_eq (s : State n b SP1Field) (fits : SourceEncodable (hints s.1)) (ok : (scan n b).Spec s) :
    table s = HintNodeOccupancy.sourceTable (hints s.1) := by
  unfold table HintNodeOccupancy.sourceTable
  rw [inventory_eq s fits ok]

private def eligible {R : Type} [One R] (q : Input n b R) (i : Fin (n+1)) : R :=
  Fin.cases 1 (fun (j : Fin n) => q.1[j.val]) i

private theorem eval_receipt (env : Environment SP1Field) (ts : Var (TotalsAt n) SP1Field) (i : Fin (n+1)) :
    eval env (receipt Expression.const ts i) = receipt id (eval env ts) i := by
  have ptr : eval env ((Address.ofNat (p := SP1Prime) i.val).map Expression.const) = Address.ofNat i.val := by
    rw [← ProvableType.Clean.const_fields,ProvableType.Clean.eval_const]
  simp only [receipt,circuit_norm,ptr,eval_atRoot,Vector.map_id_fun,id_eq]

/-- Pointer zero is always eligible. Every other receipt uses the original node's occupancy bit. -/
def rows (n b : Nat) : FiniteLookup.TaggedRows SP1Field (State n b) Receipt (n+1) where
  wires s i := (receipt Expression.const s.2 i, eligible s.1 i)
  values s i := (receipt id s.2 i, eligible s.1 i)
  eval_wires env s i := by
    simp only [circuit_norm]
    apply Prod.ext
    · rw [← ProvableStruct.Clean.eval_eq_eval,eval_receipt]
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [eligible,circuit_norm]

private theorem eligible_iff {q : Input n b SP1Field} (valid : Valid q) (i : Fin (n+1)) :
    eligible q i = 1 ↔ i.val < (hints q).length+1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [eligible]
  · have bit := (flags valid).2 j
    change q.1[j.val] = _ at bit
    simp [eligible,bit]

private theorem contains_iff {s : State n b SP1Field} (valid : Valid s.1) (r : Receipt SP1Field) :
    (rows n b).Contains s r ↔ r ∈ inventory s := by
  have count := PrefixMask.count_eq _ (flags valid).1 (flags valid).2
  simp only [FiniteLookup.TaggedRows.Contains,rows,Prod.mk.injEq,eligible_iff valid,inventory,count,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,eqn,live⟩
    refine ⟨i.val,by simpa [List.length_take,List.length_ofFn] using And.intro live i.isLt,?_⟩
    simpa only [List.getElem_take,List.getElem_ofFn] using eqn
  · rintro ⟨i,inside,eqn⟩
    simp only [List.length_take,List.length_ofFn,lt_min_iff] at inside
    exact ⟨⟨i,inside.2⟩,by simpa only [List.getElem_take,List.getElem_ofFn] using eqn, inside.1⟩

/-- A fixed allocation of weighted physical suffix receipts shares one checked prefix scan. -/
@[expose] def publications (n b count : Nat) := ((scan n b).contramap
    (J := ProvablePair (State n b) (ProvableVector (ProvablePair Receipt field) count))
    Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction ((rows n b).publications count)

/-- A passing batch authenticates every funded receipt against the native source on the decoded queue. -/
theorem publications_iff {count : Nat} (s : State n b SP1Field) (ports : Vector (Receipt SP1Field × SP1Field) count)
    (fits : SourceEncodable (hints s.1)) : (publications n b count).Spec (s,ports) ↔
    (scan n b).Spec s ∧ ∀ e ∈ ports.toList, e.2 ≠ 0 → (HintNodeOccupancy.sourceTable (hints s.1)).Spec e.1 := by
  apply and_congr_right
  intro checked
  rw [(rows n b).publications_spec, ← table_eq s fits checked]
  simp only [contains_iff ((scan_spec s).mp checked).1,table,StaticTable.ofRows]

/-- At representable pointer counts, every funded publication identifies the actual
suffix in the persistent store, including its canonical limb bounds and both occupancy totals. -/
theorem publications_bind {count : Nat} {s : State n b SP1Field} {ports : Vector (Receipt SP1Field × SP1Field) count}
    (nodes : (hints s.1).length < 2^48) (checked : (publications n b count).Spec (s,ports)) :
    ∀ e ∈ ports.toList, e.2 ≠ 0 → e.1.Bounded ∧ e.1.Binds (ofList (hints s.1)).1 := by
  have fits := encodable_of_scan s nodes checked.1
  have funded := ((publications_iff s ports fits).mp checked).2
  exact fun e mem paid => source_sound _ _ (funded e mem paid)

/-- Publication checks and prefix sums require no caller-provided validity conditions. -/
theorem publications_assumptions {count : Nat} (s : State n b SP1Field) (ports : Vector (Receipt SP1Field × SP1Field) count) :
    (publications n b count).Assumptions (s,ports) :=
  ⟨scan_assumptions s, (rows n b).publications_assumptions _⟩

end SP1Clean.HostHintQueue.PrivateSource.Suffix
