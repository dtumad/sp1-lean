module

public import SP1Clean.Native.Operations.HintQueueWordSource
public import SP1Clean.Math.SP1Field
public import ToClean.Gadgets.ByteBuffer

/-! # A private opening of the immutable source hint queue

The public bounds reserve node and byte slots. The occupied nodes are stored in
ascending immutable-pointer order, the reverse of the host's FIFO order. All
active nodes, including empty buffers, are recoverable from the checked fields.
-/

public section

open Clean

namespace SP1Clean.HostHintQueue.PrivateSource
open Circuit Gadgets Semantics Semantics.HintQueue

/-- Node occupancy followed by a bounded private buffer for each possible pointer. -/
abbrev Input (nodes bytes : Nat) := ProvablePair (fields nodes) (ProvableVector (ByteBuffer.Input bytes) nodes)

variable {nodes bytes : Nat}

/-- Private host hints in FIFO order, including any unread suffix. -/
@[expose] def hints (q : Input nodes bytes SP1Field) : List Bytes :=
  ((q.2.toList.map ByteBuffer.opened).take (PrefixMask.length q.1)).reverse

/-- Public capacities required by the honest encoder. -/
@[expose] def Fits (nodes bytes : Nat) (xs : List Bytes) : Prop :=
  xs.length ≤ nodes ∧ ∀ b ∈ xs, b.length ≤ bytes

/-- Encode a host queue with its immutable nodes in physical pointer order. -/
@[expose] def pack (nodes bytes : Nat) (xs : List Bytes) : Input nodes bytes SP1Field :=
  (Vector.ofFn (fun i => if i.val < xs.length then 1 else 0),
   Vector.ofFn fun i => ByteBuffer.pack bytes (xs.reverse[i.val]?.getD []))

private theorem fits_at {xs : List Bytes} (fits : Fits nodes bytes xs) (i : Nat) :
    (xs.reverse[i]?.getD []).length ≤ bytes := by
  by_cases h : i < xs.reverse.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact fits.2 _ (List.mem_reverse.mp (List.getElem_mem h))
  · simp [List.getElem?_eq_none (by omega : xs.reverse.length ≤ i)]

theorem hints_pack {xs : List Bytes} (fits : Fits nodes bytes xs) :
    hints (pack nodes bytes xs) = xs := by
  have count := PrefixMask.count_eq (pack nodes bytes xs).1 fits.1 (fun i => by simp [pack])
  suffices eqn : ((pack nodes bytes xs).2.toList.map ByteBuffer.opened).take xs.length = xs.reverse by
    simp only [hints, count, eqn, List.reverse_reverse]
  apply List.ext_getElem
  · simp [fits.1]
  · intro i _ hi
    simp only [List.getElem_take, List.getElem_map, Vector.getElem_toList, pack, Vector.getElem_ofFn,
      List.getElem?_eq_getElem hi, Option.getD_some]
    exact ByteBuffer.opened_pack (by decide) (fits.2 _ (List.mem_reverse.mp (List.getElem_mem hi)))

/-- The mask and every bounded buffer are checked before any of their words are used. -/
@[expose] def Valid (q : Input nodes bytes SP1Field) : Prop :=
  (PrefixMask.circuit nodes).Spec q.1 ∧ ∀ i : Fin nodes, (ByteBuffer.circuit bytes (by decide)).Spec q.2[i]

private theorem buffer_eval (env : Environment SP1Field) (qs : ProvableVector (ByteBuffer.Input bytes) nodes (Expression SP1Field))
    (i : Nat) (bound : i < nodes) :
    (eval env qs : ProvableVector (ByteBuffer.Input bytes) nodes SP1Field)[i] = (eval env qs[i].1, eval env qs[i].2) := by
  simpa only [circuit_norm] using (getElem_eval_vector (α := ByteBuffer.Input bytes) env qs i bound).symm

/-- A public setup for any source queue fitting its node and byte capacities. -/
@[expose] def circuit (nodes bytes : Nat) : FormalAssertion SP1Field (Input nodes bytes) where
  main q := do
    assertion (PrefixMask.circuit nodes) q.1
    Circuit.forEach q.2 fun b => assertion (ByteBuffer.circuit bytes (by decide)) b
  computableWitnesses := by
    intro n input env env'
    simp only [circuit_norm]
    refine ⟨⟨?_, ?_⟩, fun _ _ => rfl⟩
    · intro same
      exact FormalAssertion.toSubcircuit_computableWitnesses _ rfl (fun _ => congrArg Prod.fst same)
    · intro i same
      apply FormalAssertion.toSubcircuit_computableWitnesses _ rfl
      intro _
      rw [getElem_eval_vector (α := ByteBuffer.Input bytes), getElem_eval_vector (α := ByteBuffer.Input bytes)]
      exact congrArg (fun v : ProvableVector (ByteBuffer.Input bytes) nodes SP1Field => v[i.val]) (congrArg Prod.snd same)
  Spec := Valid
  soundness := by
    circuit_proof_start [PrefixMask.circuit, ByteBuffer.circuit]
    subst input
    simpa only [Valid, PrefixMask.circuit, ByteBuffer.circuit, circuit_norm, buffer_eval] using h_holds
  completeness := by
    circuit_proof_start [PrefixMask.circuit, ByteBuffer.circuit]
    subst input
    simpa only [Valid, PrefixMask.circuit, ByteBuffer.circuit, circuit_norm, buffer_eval] using h_spec

theorem valid_pack {xs : List Bytes} (fits : Fits nodes bytes xs) : Valid (pack nodes bytes xs) := by
  refine ⟨⟨xs.length, fits.1, fun i => by simp [pack]⟩, ?_⟩
  intro i
  exact ⟨_, fits_at fits i, by simp [pack]⟩

theorem flags {q : Input nodes bytes SP1Field} (valid : Valid q) :
    (hints q).length ≤ nodes ∧ ∀ i : Fin nodes, q.1[i] = if i.val < (hints q).length then 1 else 0 := by
  obtain ⟨k, bounded, mask⟩ := valid.1
  simpa only [hints, List.length_reverse, List.length_take, List.length_map, Vector.length_toList,
    PrefixMask.count_eq _ bounded mask, Nat.min_eq_left bounded] using And.intro bounded mask

theorem Valid.buffer {q : Input nodes bytes SP1Field} (valid : Valid q) (i : Fin nodes) :
    (ByteBuffer.opened q.2[i]).length ≤ bytes ∧ q.2[i] = ByteBuffer.pack bytes (ByteBuffer.opened q.2[i]) := by
  obtain ⟨xs, room, eqn⟩ := valid.2 i
  rw [eqn, ByteBuffer.opened_pack (by decide) room]
  exact ⟨room,rfl⟩

/-- The decoded lengths uniquely determine the Boolean masks, so validity of raw
field inputs can be decided without searching over byte lists. -/
instance validDecidable (q : Input nodes bytes SP1Field) : Decidable (Valid q) := by
  let xs := hints q
  let mask := xs.length ≤ nodes ∧ ∀ i : Fin nodes, q.1[i] = if i.val < xs.length then 1 else 0
  let canonical := ∀ i : Fin nodes, (ByteBuffer.opened q.2[i]).length ≤ bytes ∧
    q.2[i] = ByteBuffer.pack bytes (ByteBuffer.opened q.2[i])
  letI : Decidable mask := by dsimp only [mask]; infer_instance
  letI : Decidable canonical := by dsimp only [canonical]; infer_instance
  exact decidable_of_iff (mask ∧ canonical)
    ⟨fun ⟨m,b⟩ => ⟨⟨xs.length,m.1,m.2⟩,fun i => ⟨_,(b i).1,(b i).2⟩⟩, fun h => ⟨flags h,h.buffer⟩⟩

/-- Every occupied pointer exposes exactly the bytes of the corresponding semantic node. -/
theorem node_bytes {q : Input nodes bytes SP1Field} (i : Fin nodes) (live : i.val < (hints q).length) :
    let store := (ofList (hints q)).1
    (store[i.val]'(by rwa [ofList_size])).bytes = ByteBuffer.opened q.2[i] := by
  have bound : i.val < ((ofList (hints q)).1.toList.map Node.bytes).length := by simpa [ofList_size] using live
  have byteEq := List.getElem_of_eq (ofList_bytes (hints q)) (i := i.val) bound
  simpa [hints] using byteEq

end SP1Clean.HostHintQueue.PrivateSource
