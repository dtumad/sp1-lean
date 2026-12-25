module

public import SP1Clean.Native.Operations.PrivateHintQueue
public import ToClean.Air.PrefixEndLookup

/-! # The public input prefix of the private hint FIFO

The private store numbers buffers in reverse program order. Distances from its last
occupied node locate the claim's public buffers without disclosing the length of the
unread suffix. A buffer comparison includes both its byte values and its byte mask.
-/

public section

open Clean

namespace SP1Clean.HostHintQueue.PrivateSource.PublicPrefix
open Circuit Gadgets Air.Flat Semantics
variable {n b : Nat}

/-- Check a single public buffer at its distance from the FIFO head. -/
@[expose] def atDistance (n b d : Nat) (xs : Bytes) : FormalAssertion SP1Field (Input n b) :=
  (PrefixMask.fromEnd SP1Field (ByteBuffer.Input b) n d).lookup.contramap
    (fun q => (q,Clean.const (M := ByteBuffer.Input b) (ByteBuffer.pack b xs)))
    (fun q => (q,ByteBuffer.pack b xs)) (fun env q => by
      rw [← ProvableType.Clean.eval_const (env := env) (x := ByteBuffer.pack (p := SP1Prime) b xs)]
      simp only [circuit_norm])

private theorem readAt {q : Input n b SP1Field} (i : Fin n) {d : Nat} (index : i.val + d + 1 = (hints q).length) :
    (hints q)[d]'(by omega) = ByteBuffer.opened q.2[i.val] := by
  have live : i.val < (hints q).reverse.length := by rw [List.length_reverse]; omega
  have raw : (hints q).reverse[i.val] = ByteBuffer.opened q.2[i.val] := by simp [hints]
  rw [List.getElem_reverse live] at raw
  simpa only [show (hints q).length - 1 - i.val = d by omega] using raw

private theorem atDistance_spec (q : Input n b SP1Field) (valid : Valid q) (d : Nat) (xs : Bytes) (room : xs.length ≤ b) :
    (atDistance n b d xs).Spec q ↔ (hints q)[d]? = some xs := by
  rw [atDistance,FormalAssertion.contramap,(PrefixMask.fromEnd ..).lookup_spec]
  rw [PrefixMask.fromEnd_contains q d _ (flags valid).1 (flags valid).2,List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨i,index,encoded⟩
    refine ⟨by omega,?_⟩
    rw [readAt i index,encoded,ByteBuffer.opened_pack (by decide) room]
  · rintro ⟨live,same⟩
    let i : Fin n := ⟨(hints q).length - 1 - d,by have := (flags valid).1; omega⟩
    have index : i.val + d + 1 = (hints q).length := by dsimp [i]; omega
    have packed := (valid.buffer i).2
    change q.2[i.val] = ByteBuffer.pack b (ByteBuffer.opened q.2[i.val]) at packed
    refine ⟨i,index,?_⟩
    rwa [← readAt i index,same] at packed

/-- Wire the claim's FIFO prefix in program order, with its first buffer at the private top. -/
@[expose] def lookups (n b : Nat) (publicHints : List Bytes) : FormalAssertion SP1Field (Input n b) :=
  FormalAssertion.all (List.ofFn fun i : Fin publicHints.length => atDistance n b i.val publicHints[i.val])

/-- Exactly the original public list is present, with an arbitrary unread private suffix. -/
private theorem lookups_spec (q : Input n b SP1Field) (valid : Valid q) (publicHints : List Bytes)
    (room : ∀ xs ∈ publicHints, xs.length ≤ b) :
    (lookups n b publicHints).Spec q ↔ publicHints <+: hints q := by
  simp only [lookups,FormalAssertion.all_spec,List.forall_mem_ofFn_iff,List.prefix_iff_getElem?]
  constructor
  · intro ok i inside
    exact (atDistance_spec q valid i _ (room _ (List.getElem_mem inside))).mp (ok ⟨i,inside⟩)
  · intro pref i
    exact (atDistance_spec q valid i.val _ (room _ (List.getElem_mem i.isLt))).mpr (pref i.val i.isLt)

private theorem fits_decoded (q : Input n b SP1Field) (valid : Valid q) : Fits n b (hints q) := by
  refine ⟨(flags valid).1,?_⟩
  intro xs member
  obtain ⟨i,hi,eqn⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr member)
  have inside : i < n := (by simpa using hi : i < (hints q).length).trans_le (flags valid).1
  have decoded : (hints q).reverse[i] = ByteBuffer.opened q.2[i] := by simp [hints]
  rw [decoded] at eqn
  rw [← eqn]
  exact (valid.buffer ⟨i,inside⟩).1

/-- Reject public inputs that exceed the allocation. Otherwise read each claimed buffer at
its public distance from the private FIFO head. -/
@[expose] def circuit (n b : Nat) (publicHints : List Bytes) : FormalAssertion SP1Field (Input n b) :=
  if publicHints.length ≤ n && publicHints.all (fun xs => xs.length ≤ b) then lookups n b publicHints
  else FormalAssertion.reject

/-- At every capacity the arithmetic check is equivalent to the semantic FIFO prefix. -/
theorem circuit_spec (q : Input n b SP1Field) (valid : Valid q) (publicHints : List Bytes) :
    (circuit n b publicHints).Spec q ↔ publicHints <+: hints q := by
  unfold circuit
  split
  next fits =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fits
    exact lookups_spec q valid publicHints fits.2
  next bad =>
    change False ↔ _
    refine ⟨False.elim,fun prefixOk => bad ?_⟩
    have room := fits_decoded q valid
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨prefixOk.length_le.trans room.1,fun xs mem => room.2 xs (prefixOk.sublist.subset mem)⟩

/-- Decide whether the prefix contains the packed bytes at this distance from its end. -/
scoped instance atDistanceDecidable (q : Input n b SP1Field) (d : Nat) (xs : Bytes) :
    Decidable ((atDistance n b d xs).Spec q) := by
  let rows := PrefixMask.fromEnd SP1Field (ByteBuffer.Input b) n d
  let wanted := ByteBuffer.pack (p := SP1Prime) b xs
  letI : Decidable (rows.Contains q wanted) := by unfold FiniteLookup.TaggedRows.Contains; infer_instance
  exact decidable_of_iff _ (rows.lookup_spec (q,wanted)).symm

/-- The native decoder evaluates the same publicly indexed queries as the exported circuit. -/
instance circuitDecidable (q : Input n b SP1Field) (ps : List Bytes) : Decidable ((circuit n b ps).Spec q) := by
  unfold circuit
  split
  · exact decidable_of_iff (∀ i : Fin ps.length, (atDistance n b i.val ps[i.val]).Spec q)
      (by simp only [lookups,FormalAssertion.all_spec,List.forall_mem_ofFn_iff])
  · exact isFalse id

/-- Prefix lookup needs no additional assumptions on the raw input fields. -/
theorem circuit_assumptions (q : Input n b SP1Field) (ps : List Bytes) : (circuit n b ps).Assumptions q := by
  unfold circuit
  split
  · apply (FormalAssertion.all_assumptions ..).mpr
    simp only [List.forall_mem_ofFn_iff]
    intro i
    trivial
  · trivial
end SP1Clean.HostHintQueue.PrivateSource.PublicPrefix
