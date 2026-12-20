/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootAdvice
public import SP1Clean.Native.Operations.WriteStreamSource
import SP1Clean.Proofs.Completeness.WriteStreamCapacity
public import ToClean.Gadgets.PrefixLookup
public import Mathlib.Data.List.Nodup

/-! # WRITE metadata from bounded boot advice

The three output streams always have length records. A reply contributes its
descriptor, return count, request length and all returned lengths together.
The reply mask therefore picks a prefix of the public row order. The two
private output lengths each need just three linear forms in the byte mask.
-/

public section

open Clean

namespace SP1Clean.Export.BootStreamRows

open Circuit Gadgets Semantics Machine FormalModel BootClaim BootExecution WriteEffects

/-- Both WRITE providers consume these same slices of the boot streams. -/
@[expose] def streams (c : BootClaim) (d : EndpointData c) : WriteStreams :=
  ⟨d.stdout, d.stderr, c.output, c.publicInputs.replies.take d.consumed.val⟩

theorem fromEndpoints (c : BootClaim) (hs : List Bytes) (d : EndpointData c)
    (pc : BitVec 64) (clock : Nat) (es : List (MemLoc × BitVec 64)) :
    WriteStreams.fromEndpoints (c.boot hs).host ((d.opening pc clock es).snapshot c).host =
      streams c d := by
  change WriteStreams.mk d.stdout d.stderr c.output (c.publicInputs.replies.take
    (c.publicInputs.replies.length - (c.publicInputs.replies.drop d.consumed.val).length)) = _
  rw [List.length_drop, Nat.sub_sub_self (Nat.le_of_lt_succ d.consumed.isLt), streams]

/-- A public representability check for all advice assignments at this capacity. -/
@[expose] def publicCost (c : BootClaim) (cap : AdviceCapacity) : Nat :=
  3 + cap.output + cap.output + c.output.length + (c.publicInputs.replies.map HookReply.payloadCost).sum

/-- The incoming boundary pays for all replies, even unused ones. The outgoing
boundary pays for the public output. The native output budget covers each mask. -/
theorem publicCost_lt (c : BootClaim) (cap : AdviceCapacity) (hs : List Bytes)
    (d : EndpointData c) (pc : BitVec 64) (clock : Nat) (es : List (MemLoc × BitVec 64))
    (space : cap.output < SP1Prime)
    (initial : (c.boot hs).host.payloadCost < SP1Prime)
    (final : ((d.opening pc clock es).snapshot c).host.payloadCost < SP1Prime) :
    publicCost c cap < 2^48 := by
  have lo : (c.publicInputs.replies.map HookReply.payloadCost).sum < SP1Prime := by
    change ((c.boot hs).host.replies.map HookReply.payloadCost).sum < _
    unfold HostState.payloadCost at initial
    omega
  have hi : c.output.length < SP1Prime := by
    change ((d.opening pc clock es).snapshot c).host.io.publicOutput.length < _
    simp only [HostState.payloadCost, bytePayloadCost] at final
    omega
  unfold publicCost
  have : SP1Prime < 2^40 := by decide
  omega

variable {cap : AdviceCapacity}

theorem inventory (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (valid : Advice.Valid x) (small : publicCost c cap < 2^48) :
    inventoryOK (streams c (Advice.endpoint c x)) = true := by
  have room := ((Advice.valid_iff c x).mp valid).1.2.2
  have budget := congrArg (fun rs : List HookReply => (rs.map HookReply.payloadCost).sum)
    (List.take_append_drop (Advice.endpoint c x).consumed.val c.publicInputs.replies)
  simp only [List.map_append, List.sum_append] at budget
  apply inventoryOK_of_cost
  simp only [streamCost, streams, publicCost] at small ⊢
  omega

-- Prove freshness at the typed query level before lowering the record fields.
private abbrev Item := Query × Nat

private def hook (z : HookReply × Nat) : List Item :=
  [(.descriptor z.2, z.1.request.descriptor.toNat), (.returnCount z.2, z.1.hints.length),
   (.length (.request z.2), z.1.request.input.length)] ++
    z.1.hints.zipIdx.map fun y => (.length (.returned z.2 y.2), y.1.length)

private def items (s : WriteStreams) : List Item :=
  [(.length .stdout, s.stdout.length), (.length .stderr, s.stderr.length),
   (.length .publicOutput, s.publicOutput.length)] ++ s.hooks.zipIdx.flatMap hook

private def encode (e : Item) : Record SP1Field := e.1.encode e.2

private theorem metadata (s : WriteStreams) :
    metadataRows (p := SP1Prime) s = (items s).map encode := by
  rw [metadataRows, items, List.map_append, List.map_flatMap]
  refine congrArg₂ List.append rfl (List.flatMap_congr ?_)
  rintro ⟨reply, r⟩ _
  rw [hook, List.map_append, List.map_map]
  refine congrArg₂ List.append rfl (List.map_congr_left ?_)
  rintro ⟨bs, h⟩ _
  rfl

private theorem lookup (s : WriteStreams) (e : Item) (h : e ∈ items s) :
    e.1.lookup s = some e.2 := by
  rw [items, List.mem_append] at h
  rcases h with out | rest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at out
    rcases out with rfl | rfl | rfl <;> rfl
  obtain ⟨⟨reply, r⟩, used, mem⟩ := List.mem_flatMap.mp rest
  have found := List.mk_mem_zipIdx_iff_getElem?.mp used
  simp only [hook, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl | rfl) | returned
  · simp [Query.lookup, found]
  · simp [Query.lookup, found]
  · simp [Query.lookup, StreamKey.contents, found]
  · obtain ⟨⟨bs, i⟩, present, rfl⟩ := List.mem_map.mp returned
    simp [Query.lookup, StreamKey.contents, found, List.mk_mem_zipIdx_iff_getElem?.mp present]

private def owner : Query → Option Nat
  | .descriptor r | .returnCount r | .length (.request r) | .length (.returned r _) => some r
  | _ => none

private theorem hook_owner (z : HookReply × Nat) (e : Item) (h : e ∈ hook z) :
    owner e.1 = some z.2 := by
  simp only [hook, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl) | h
  · rfl
  · rfl
  · rfl
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    rfl

private theorem nodup_hook (z : HookReply × Nat) : (hook z).Nodup := by
  have hints : (z.1.hints.zipIdx.map fun y =>
      (Query.length (.returned z.2 y.2), y.1.length)).Nodup := by
    apply List.Nodup.of_map (fun e : Item => e.1.coordinates.1.coordinates.2.2)
    rw [List.map_map]
    change (z.1.hints.zipIdx.map Prod.snd).Nodup
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  simp [hook, hints]

private theorem nodup_items (s : WriteStreams) : (items s).Nodup := by
  rw [items, List.nodup_append']
  refine ⟨by simp, ?_, ?_⟩
  · have replies : (s.hooks.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    rw [List.nodup_flatMap]
    refine ⟨fun z _ => nodup_hook z, (List.pairwise_map.mp replies).imp ?_⟩
    intro a b diff e left right
    exact diff (Option.some.inj ((hook_owner a e left).symm.trans (hook_owner b e right)))
  · intro e out rest
    obtain ⟨z, _, h⟩ := List.mem_flatMap.mp rest
    have impossible := hook_owner z e h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at out
    rcases out with rfl | rfl | rfl <;> cases impossible

/-- Repeated lengths and equal buffers still have distinct typed coordinates. -/
theorem nodup_metadata (s : WriteStreams) (ok : inventoryOK s = true) :
    (metadataRows (p := SP1Prime) s).Nodup := by
  rw [metadata]
  apply (nodup_items s).map_on
  intro a ha b hb same
  have recover (e : Item) (h : e ∈ items s) :
      (encode e).query? = some e.1 ∧ Address.toNat (encode e).value = e.2 :=
    e.1.decode_encode e.2 (Query.fits_of_inventory ok (lookup s e h))
  have left := recover a ha
  have right := recover b hb
  rw [same] at left
  exact Prod.ext (Option.some.inj (left.1.symm.trans right.1)) (left.2.symm.trans right.2)

/-- The eligibility bit is independent of the submitted multiplicity. -/
abbrev Entry := StaticTable.Entry Record SP1Field

/-- The same inactive record is used for unconsumed hooks and table padding. -/
@[expose] def blank : Entry := ⟨fromElements (Vector.replicate (size Record) 0), 0⟩

private def live (row : Record SP1Field) : Entry := ⟨row, 1⟩

private def gate (bit : SP1Field) (e : Item) : Entry :=
  ⟨fromElements ((toElements (encode e)).map (bit * ·)), bit⟩

private theorem gate_zero (e : Item) : gate 0 e = blank := by
  have zeros : (toElements (encode e)).map ((0 : SP1Field) * ·) =
      Vector.replicate (size Record) 0 := by
    ext i hi
    simp
  rw [gate, zeros]
  rfl

private theorem gate_one (e : Item) : gate 1 e = live (encode e) := by
  have ones : (toElements (encode e)).map ((1 : SP1Field) * ·) = toElements (encode e) := by
    ext i hi
    simp
  rw [gate, ones, ProvableType.fromElements_toElements]
  rfl

/-- Select each 16-bit limb by telescoping on the existing byte prefix. -/
def output {n : Nat} (key : StreamKey) (mask : Vector SP1Field n) : Entry :=
  live { (Query.length key).encode 0 with
    value := Vector.ofFn fun j =>
      PrefixMask.select (fun k => (Address.ofNat (p := SP1Prime) k)[j.val]) mask }

private theorem output_pack {n : Nat} (key : StreamKey) (bs : Bytes) (room : bs.length ≤ n) :
    output key (ByteBuffer.pack (p := SP1Prime) n bs).1 =
      live ((Query.length key).encode bs.length) := by
  have len : (Vector.ofFn fun j : Fin 3 =>
      PrefixMask.select (fun k => (Address.ofNat (p := SP1Prime) k)[j.val])
        (ByteBuffer.pack (p := SP1Prime) n bs).1) = Address.ofNat bs.length := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact PrefixMask.select_eq _ _ room (fun j => by simp [ByteBuffer.pack])
  rw [output, len]
  rfl

private def gated {n : Nat} (used : Vector SP1Field n) (z : HookReply × Nat) : List Entry :=
  (hook z).map (gate (ByteBuffer.read used z.2))

private theorem gated_prefix (rs : List HookReply) (k : Nat) (fit : k ≤ rs.length)
    (used : Vector SP1Field rs.length) (bits : ∀ i, ByteBuffer.read used i = if i < k then 1 else 0) :
    ∃ tail : List Entry, (∀ e ∈ tail, e = blank) ∧
      rs.zipIdx.flatMap (gated used) =
        ((rs.take k).zipIdx.flatMap hook).map (live ∘ encode) ++ tail := by
  have splitAt : rs.zipIdx = (rs.take k).zipIdx ++ (rs.drop k).zipIdx k := by
    calc
      _ = (rs.take k ++ rs.drop k).zipIdx :=
        congrArg (fun ys => ys.zipIdx) (List.take_append_drop k rs).symm
      _ = _ := by rw [List.zipIdx_append, List.length_take, Nat.min_eq_left fit, Nat.zero_add]
  refine ⟨((rs.drop k).zipIdx k).flatMap (gated used), ?_, ?_⟩
  · intro e h
    obtain ⟨z, hz, row⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp row
    rw [bits, ite_eq_right (Nat.not_lt.mpr (List.le_snd_of_mem_zipIdx hz)), gate_zero]
  · rw [splitAt, List.flatMap_append, List.map_flatMap]
    refine congrArg₂ List.append (List.flatMap_congr ?_) rfl
    intro z hz
    have bound : z.2 < k := by
      have h := List.snd_lt_add_of_mem_zipIdx hz
      simpa only [Nat.zero_add, List.length_take, Nat.min_eq_left fit] using h
    rw [gated, bits, ite_eq_left bound]
    exact List.map_congr_left fun e _ => gate_one e

/-- Public row order. A single reply bit controls its complete group of records. -/
def entries (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) : Array Entry :=
  ([output .stdout x.stdout.1, output .stderr x.stderr.1,
    live ((Query.length .publicOutput).encode c.output.length)] ++
      c.publicInputs.replies.zipIdx.flatMap (gated x.repliesUsed)).toArray

/-- The private front of the array is exactly the native metadata list. -/
theorem entries_eq (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (valid : Advice.Valid x) :
    ∃ tail : List Entry, (∀ e ∈ tail, e = blank) ∧
      entries c x = ((metadataRows (p := SP1Prime) (streams c (Advice.endpoint c x))).map
        (fun r => StaticTable.Entry.mk r 1) ++ tail).toArray := by
  let d := Advice.endpoint c x
  obtain ⟨room, eq⟩ := (Advice.valid_iff c x).mp valid
  have bits (i : Nat) : ByteBuffer.read x.repliesUsed i = if i < d.consumed.val then 1 else 0 := by
    have mask : x.repliesUsed = Vector.ofFn (fun j => if j.val < d.consumed.val then 1 else 0) :=
      congrArg Advice.repliesUsed eq
    rw [mask]
    by_cases h : i < c.publicInputs.replies.length
    · simp [ByteBuffer.read, h]
    · have le := Nat.le_of_lt_succ d.consumed.isLt
      simp [ByteBuffer.read, h, show ¬i < d.consumed.val by omega]
  obtain ⟨tail, off, hooks⟩ := gated_prefix c.publicInputs.replies d.consumed.val
    (Nat.le_of_lt_succ d.consumed.isLt) x.repliesUsed bits
  refine ⟨tail, off, ?_⟩
  have out : x.stdout = ByteBuffer.pack cap.output d.stdout := congrArg Advice.stdout eq
  have err : x.stderr = ByteBuffer.pack cap.output d.stderr := congrArg Advice.stderr eq
  rw [entries, hooks, out, err, output_pack _ _ room.2.2.1, output_pack _ _ room.2.2.2, metadata]
  simp only [items, streams, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.append_assoc]
  rfl

end SP1Clean.Export.BootStreamRows
