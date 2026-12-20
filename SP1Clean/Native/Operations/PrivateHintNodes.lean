module

public import SP1Clean.Native.Operations.PrivateHintQueue
import SP1Clean.Native.Operations.HintQueueSource
public import ToClean.Gadgets.PrefixLookup
public import ToClean.Air.TaggedLookup

/-! # Immutable node metadata from the private source opening

The one-based pointer fixes the preceding tail in the canonical initial store.
Each limb of HINT_LEN's return word is a linear expression in the byte mask,
including when an occupied node has no bytes.
-/

public section

open Clean

namespace SP1Clean.HostHintQueue.PrivateSource
open Circuit Gadgets Semantics Semantics.HintQueue
variable {nodes bytes : Nat}

private def lengthLimb (i : Fin 4) (n : Nat) : SP1Field := (Word.ofBitVec64 (BitVec.ofNat 64 n))[i]

/-- A public physical position determines both pointers. Only the length is private. -/
def nodeRecord {R : Type} (embed : SP1Field → R) (select : (Nat → SP1Field) → Vector R bytes → R)
    (i : Nat) (mask : Vector R bytes) : NodeRecord R :=
  ⟨(Address.ofNat (p := SP1Prime) (i+1)).map embed, (Address.ofNat (p := SP1Prime) i).map embed,
    Vector.ofFn fun j => select (lengthLimb j) mask⟩

private theorem eval_nodeRecord (env : Environment SP1Field) (i : Nat) (mask : Var (fields bytes) SP1Field) :
    eval env (nodeRecord .const PrefixMask.selectExpr i mask) =
      nodeRecord id PrefixMask.select i (eval env mask) := by
  have addr (k : Nat) : eval env ((Address.ofNat (p := SP1Prime) k).map Expression.const) =
        Address.ofNat (p := SP1Prime) k := by
    rw [← ProvableType.Clean.const_fields, ProvableType.Clean.eval_const]
  simp only [nodeRecord, circuit_norm, addr, Vector.map_id_fun, id_eq, NodeRecord.mk.injEq,
    true_and]
  ext j hj
  simp only [Vector.getElem_ofFn, PrefixMask.eval_selectExpr]

private theorem native_tail (xs : List Bytes) (i : Fin (ofList xs).1.size) :
    (ofList xs).1[i.val].tail = i.val := by
  have inside : i.val < xs.reverse.length := by simpa only [List.length_reverse, ← ofList_size] using i.isLt
  have read := node?_prepend_at #[] 0 xs (List.getElem?_eq_getElem inside)
  have actual : node? (ofList xs).1 (i.val+1) = some (ofList xs).1[i.val] := Array.getElem?_eq_getElem i.isLt
  have eqn : (ofList xs).1[i.val] = ⟨xs.reverse[i.val], if i.val = 0 then 0 else i.val⟩ := by
    apply Option.some.inj
    rw [← actual]
    simpa only [Array.size_empty, Nat.zero_add, ofList] using read
  rw [eqn]
  split <;> rename_i h <;> simp [h]

private theorem nodeRecord_native {q : Input nodes bytes SP1Field} (valid : Valid q) (i : Fin nodes)
    (live : i.val < (hints q).length) :
    nodeRecord id PrefixMask.select i.val q.2[i].1 =
      NodeRecord.encode (i.val+1) ((ofList (hints q)).1[i.val]'(by rwa [ofList_size])) := by
  let j : Fin (ofList (hints q)).1.size := ⟨i.val,by rwa [ofList_size]⟩
  have tail := native_tail (hints q) j
  obtain ⟨xs,room,encoded⟩ := valid.2 i
  have actual := node_bytes (q := q) i live
  rw [encoded, ByteBuffer.opened_pack (by decide) room] at actual
  simp only [nodeRecord, NodeRecord.encode, Vector.map_id_fun, id_eq, actual, NodeRecord.mk.injEq,
    true_and]
  refine ⟨congrArg Address.ofNat tail.symm, ?_⟩
  ext k hk
  simp only [Vector.getElem_ofFn, encoded]
  exact PrefixMask.select_eq (lengthLimb ⟨k,hk⟩) _ room (fun _ => by simp [ByteBuffer.pack])

/-- The eligible metadata rows of this opening, including empty occupied nodes. -/
@[expose] def ContainsNode (q : Input nodes bytes SP1Field) (r : NodeRecord SP1Field) : Prop :=
  ∃ i : Fin nodes, q.1[i] = 1 ∧ nodeRecord id PrefixMask.select i.val q.2[i].1 = r

/-- Metadata computed from private fields has exactly the native node source's language. -/
theorem containsNode_iff {q : Input nodes bytes SP1Field} (valid : Valid q) (short : (hints q).length < 2^48)
    (r : NodeRecord SP1Field) : ContainsNode q r ↔ (sourceTable (hints q)).Spec r := by
  rw [sourceTable_spec, and_iff_right short]
  constructor
  · rintro ⟨i,active,same⟩
    have live : i.val < (hints q).length := by
      by_contra h
      simp [(flags valid).2 i,h] at active
    exact ⟨⟨i.val,by rwa [ofList_size]⟩, (nodeRecord_native valid i live).symm.trans same⟩
  · rintro ⟨j,same⟩
    have live : j.val < (hints q).length := by simpa only [ofList_size] using j.isLt
    let i : Fin nodes := ⟨j.val, live.trans_le (flags valid).1⟩
    exact ⟨i,by simp only [(flags valid).2 i,i,live,↓reduceIte],(nodeRecord_native valid i live).trans same⟩

/-- Use the original occupancy bit for eligibility, including on a zero-length buffer. -/
@[expose] def nodeRows (nodes bytes : Nat) : Air.Flat.FiniteLookup.TaggedRows SP1Field (Input nodes bytes) NodeRecord nodes where
  wires q i := (nodeRecord .const PrefixMask.selectExpr i.val q.2[i].1,q.1[i])
  values q i := (nodeRecord id PrefixMask.select i.val q.2[i].1,q.1[i])
  eval_wires env q i := by
    have buf := congrArg Prod.fst (getElem_eval_vector (α := ByteBuffer.Input bytes) env q.2 i.val i.isLt)
    simp only [circuit_norm] at buf
    simp only [circuit_norm]
    apply Prod.ext
    · rw [← ProvableStruct.Clean.eval_eq_eval, eval_nodeRecord, buf]
    · simp only [circuit_norm]

theorem nodeRows_contains (q : Input nodes bytes SP1Field) (r : NodeRecord SP1Field) :
    (nodeRows nodes bytes).Contains q r ↔ ContainsNode q r := by
  simp only [Air.Flat.FiniteLookup.TaggedRows.Contains,nodeRows,ContainsNode,Prod.mk.injEq,and_comm]

/-- Authenticate a node actually observed by HINT_LEN or the HINT_READ header. -/
@[expose] def nodeLookup (nodes bytes : Nat) : FormalAssertion SP1Field (ProvablePair (Input nodes bytes) NodeRecord) :=
  ((circuit nodes bytes).contramap (J := ProvablePair (Input nodes bytes) NodeRecord)
    Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction (nodeRows nodes bytes).lookup

theorem nodeLookup_assumptions (q : Input nodes bytes SP1Field) (r : NodeRecord SP1Field) :
    (nodeLookup nodes bytes).Assumptions (q,r) := ⟨trivial,trivial⟩

/-- The raw lookup checks validity of the whole opening and membership of this node. -/
theorem nodeLookup_iff (q : Input nodes bytes SP1Field) (r : NodeRecord SP1Field) :
    (nodeLookup nodes bytes).Spec (q,r) ↔ Valid q ∧ ContainsNode q r :=
  and_congr_right fun _ => ((nodeRows nodes bytes).lookup_spec _).trans (nodeRows_contains q r)

instance nodeLookupDecidable (q : Input nodes bytes SP1Field) (r : NodeRecord SP1Field) : Decidable ((nodeLookup nodes bytes).Spec (q,r)) := by
  letI : Decidable (ContainsNode q r) := by unfold ContainsNode; infer_instance
  exact decidable_of_iff (Valid q ∧ ContainsNode q r) (nodeLookup_iff q r).symm

/-- The arithmetic lookup accepts exactly the nodes eligible in the installed provider. -/
theorem nodeLookup_spec (q : Input nodes bytes SP1Field) (r : NodeRecord SP1Field) (short : (hints q).length < 2^48) :
    (nodeLookup nodes bytes).Spec (q,r) ↔ Valid q ∧ (sourceTable (hints q)).Spec r := by
  rw [nodeLookup_iff]
  exact and_congr_right fun valid => containsNode_iff valid short r

/-- A passing query recovers the length word observed by the host on the original store. -/
theorem nodeLookup_hintLength {q : Input nodes bytes SP1Field} {r : NodeRecord SP1Field} (bound : nodes < 2^48)
    (ok : (nodeLookup nodes bytes).Spec (q,r)) :
    hintLength? (ofList (hints q)).1 (Address.toNat r.pointer) = some (Word.toBitVec64 r.length) := by
  have short := (flags (q := q) ok.1).1.trans_lt bound
  exact (sourceTable_sound _ _ ((nodeLookup_spec q r short).mp ok).2).2.hintLength

end SP1Clean.HostHintQueue.PrivateSource
