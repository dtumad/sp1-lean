/-
Authors: Devon Tuma
-/
module

import SP1Clean.Export.BootBlockKeys
public import SP1Clean.Export.BootStreamRows
public import ToClean.Air.PackedRows

/-! # Three public ranges for the WRITE block provider

Standard output and error each use aligned groups of eight adjacent advice
bytes. The public output and all hook blocks form a third range. The live
blocks of each range form a prefix, so a single omitted tag detects overflow.
The selected blocks keep their original order without shifting a byte array
by a private offset.
-/

public section

namespace SP1Clean.Export.BootBlockRows

open Clean.Air.Flat.PackedRows Gadgets Semantics FormalModel BootExecution WriteEffects

private abbrev Block := StreamBlock SP1Field
private abbrev Rows := List (SP1Field × Block)

private def live (b : Block) : SP1Field × Block := (1, b)

private def Prefix (xs : Rows) (bs : List Block) : Prop :=
  ∃ tail : Rows, (∀ e ∈ tail, e.1 = 0) ∧ xs = bs.map live ++ tail

private def omitted (xs : Rows) (m : Nat) : SP1Field := (xs[m]?.map Prod.fst).getD 0

private theorem Prefix.omitted_iff {xs : Rows} {bs : List Block} (h : Prefix xs bs) (m : Nat) :
    omitted xs m = 0 ↔ bs.length ≤ m := by
  obtain ⟨tail, off, rfl⟩ := h
  unfold omitted
  rcases Nat.lt_or_ge m bs.length with inside | outside
  · rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map,
      List.getElem?_eq_getElem inside]
    simp [live, Nat.not_le.mpr inside]
  · rw [List.getElem?_append_right (by simpa using outside)]
    cases eq : tail[m - (bs.map live).length]? with
    | none => simp [outside]
    | some e => simp [outside, off e (List.mem_of_getElem? eq)]

private theorem Prefix.binary {xs : Rows} {bs : List Block} (h : Prefix xs bs) (m : Nat) :
    Binary (xs.take m) := by
  obtain ⟨tail, off, rfl⟩ := h
  intro e he
  rcases List.mem_append.mp (List.mem_of_mem_take he) with front | back
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp front
    exact Or.inr rfl
  · exact Or.inl (off e back)

private theorem Prefix.selected_eq {xs : Rows} {bs : List Block} {m : Nat}
    (h : Prefix xs bs) (fit : omitted xs m = 0) : selected (xs.take m) = bs := by
  have room := (h.omitted_iff m).mp fit
  obtain ⟨tail, off, rfl⟩ := h
  rw [List.take_append, List.take_of_length_le (by simpa using room : (bs.map live).length ≤ m),
    selected_append]
  have disabled (k : Nat) : selected (tail.take k) = [] := by
    exact selected_nil_of_off _ fun e he => off e (List.mem_of_mem_take he)
  rw [disabled, List.append_nil]
  simp [selected, List.filter_map, Function.comp_def, live]

private def packet (key : StreamKey) (i : Nat) (used : SP1Field) (read : Nat → SP1Field) : Block :=
  let (tag, r, h) := key.coordinates
  ⟨tag, Address.ofNat r, Address.ofNat h, Address.ofNat i, used,
    Vector.ofFn fun j => read (i * 8 + j.val)⟩

private theorem packet_eq (key : StreamKey) (bs : Bytes) (i : Nat) :
    packet key i (min 8 (bs.length - 8 * i) : Nat) (fun j => (bs[j]?.getD 0).toNat) =
      encodeBlock key bs i := by
  have lanes : (Vector.ofFn fun j : Fin 8 => ((bs[i * 8 + j.val]?.getD 0).toNat : SP1Field)) =
      (HintQueue.wordBytes bs i).map (fun b => (b.toNat : SP1Field)) := by
    apply Vector.ext
    intro j hj
    simp only [HintQueue.wordBytes, Vector.getElem_ofFn, Vector.getElem_map]
  rw [packet, encodeBlock, lanes]

private def blocks (key : StreamKey) (bs : Bytes) : List Block :=
  (List.range (blockCount bs)).map (encodeBlock key bs)

-- Cache each public string once instead of traversing its list for every lane.
private def render (z : StreamKey × Bytes) : List Block :=
  let bytes := z.2.toArray
  (List.range ((bytes.size + 7) / 8)).map fun i =>
    packet z.1 i (min 8 (bytes.size - 8 * i) : Nat) fun j => (bytes[j]?.getD 0).toNat

private theorem render_eq : render = fun (key, bs) => blocks key bs := by
  funext z
  rcases z with ⟨key, bs⟩
  simp only [render, List.size_toArray, List.getElem?_toArray, packet_eq, blocks, blockCount]

private def hookBlocks (z : HookReply × Nat) : List Block :=
  ((StreamKey.request z.2, z.1.request.input) ::
    z.1.hints.zipIdx.map fun y => (StreamKey.returned z.2 y.2, y.1)).flatMap render

private def lastBlocks (out : Bytes) (rs : List HookReply) : List Block :=
  render (.publicOutput, out) ++ rs.zipIdx.flatMap hookBlocks

private theorem native (s : WriteStreams) :
    dataBlocks (p := SP1Prime) s = blocks .stdout s.stdout ++ blocks .stderr s.stderr ++
      lastBlocks s.publicOutput s.hooks := by
  rw [lastBlocks, render_eq, dataBlocks, buffers, List.flatMap_append, List.flatMap_assoc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  refine congrArg₂ List.append rfl (congrArg₂ List.append rfl (congrArg₂ List.append rfl ?_))
  apply List.flatMap_congr
  rintro ⟨reply, r⟩ _
  rw [hookBlocks, render_eq]
  rfl

variable {n : Nat}

private def used (mask : Vector SP1Field n) (i : Nat) : SP1Field :=
  ∑ j : Fin 8, ByteBuffer.read mask (i * 8 + j.val)

private theorem used_pack {bs : Bytes} (room : bs.length ≤ n) (i : Nat) :
    used (ByteBuffer.pack n bs).1 i = (min 8 (bs.length - 8 * i) : Nat) := by
  rw [used, Fin.sum_univ_eq_sum_range (fun j =>
    ByteBuffer.read (ByteBuffer.pack (p := SP1Prime) n bs).1 (i * 8 + j))]
  simp_rw [ByteBuffer.read_flag room]
  rw [← Finset.sum_filter]
  have lanes : (Finset.range 8).filter (fun j => i * 8 + j < bs.length) =
      Finset.range (min 8 (bs.length - 8 * i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    omega
  rw [lanes]
  simp

/-- A single read of the first flag determines activity. Summing the eight
flags preserves the extent of a short final block, even when every byte is zero. -/
def outputRow (key : StreamKey) (x : ByteBuffer.Input n SP1Field) (i : Nat) : SP1Field × StreamBlock SP1Field :=
  (ByteBuffer.read x.1 (i * 8), packet key i (used x.1 i) (ByteBuffer.read x.2))

private def output (key : StreamKey) (x : ByteBuffer.Input n SP1Field) : Rows :=
  (List.range ((n + 7) / 8)).map (outputRow key x)

private theorem output_prefix (key : StreamKey) {bs : Bytes} (room : bs.length ≤ n) :
    Prefix (output key (ByteBuffer.pack n bs)) (blocks key bs) := by
  have cap : blockCount bs ≤ (n + 7) / 8 := by unfold blockCount; omega
  have splitAt := List.range_add (n := blockCount bs) (m := (n + 7) / 8 - blockCount bs)
  rw [Nat.add_sub_of_le cap] at splitAt
  let extra := (List.range ((n + 7) / 8 - blockCount bs)).map (blockCount bs + ·)
  rw [output, splitAt, List.map_append]
  refine ⟨extra.map (outputRow key (ByteBuffer.pack n bs)), ?_, congrArg₂ List.append ?_ rfl⟩
  · intro e h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    have beyond : ¬(blockCount bs + j) * 8 < bs.length := by unfold blockCount; omega
    simp only [outputRow, ByteBuffer.read_flag room, ite_eq_right beyond]
  · rw [blocks, List.map_map]
    apply List.map_congr_left
    intro i hi
    have index := List.mem_range.mp hi
    unfold blockCount at index
    have inside : i * 8 < bs.length := by omega
    have read : ByteBuffer.read (ByteBuffer.pack (p := SP1Prime) n bs).2 =
        fun j => ((bs[j]?.getD 0).toNat : SP1Field) := funext (ByteBuffer.read_byte room)
    rw [outputRow, ByteBuffer.read_flag room, ite_eq_left inside, used_pack room, read, packet_eq]
    rfl

private def gated (mask : Vector SP1Field n) (z : HookReply × Nat) : Rows :=
  (hookBlocks z).map fun b => (ByteBuffer.read mask z.2, b)

private def lastRows (out : Bytes) (rs : List HookReply) (mask : Vector SP1Field rs.length) : Rows :=
  (render (.publicOutput, out)).map live ++ rs.zipIdx.flatMap (gated mask)

private theorem last_prefix (out : Bytes) (rs : List HookReply) (mask : Vector SP1Field rs.length)
    (k : Nat) (fit : k ≤ rs.length) (bits : ∀ i, ByteBuffer.read mask i = if i < k then 1 else 0) :
    Prefix (lastRows out rs mask) (lastBlocks out (rs.take k)) := by
  have splitAt : rs.zipIdx = (rs.take k).zipIdx ++ (rs.drop k).zipIdx k := by
    calc
      _ = (rs.take k ++ rs.drop k).zipIdx :=
        congrArg (fun ys => ys.zipIdx) (List.take_append_drop k rs).symm
      _ = _ := by rw [List.zipIdx_append, List.length_take, Nat.min_eq_left fit, Nat.zero_add]
  refine ⟨((rs.drop k).zipIdx k).flatMap (gated mask), ?_, ?_⟩
  · intro e h
    obtain ⟨z, hz, row⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp row
    exact (bits z.2).trans (ite_eq_right (Nat.not_lt.mpr (List.le_snd_of_mem_zipIdx hz)))
  · rw [lastRows, splitAt, List.flatMap_append, lastBlocks, List.map_append, List.map_flatMap,
      List.append_assoc]
    refine congrArg₂ List.append rfl (congrArg₂ List.append (List.flatMap_congr ?_) rfl)
    intro z hz
    have bound : z.2 < k := by
      have h := List.snd_lt_add_of_mem_zipIdx hz
      simpa only [Nat.zero_add, List.length_take, Nat.min_eq_left fit] using h
    rw [gated]
    apply List.map_congr_left
    intro b _
    rw [bits, ite_eq_left bound, live]

variable {cap : AdviceCapacity}

private def rest (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) : Rows :=
  lastRows c.output c.publicInputs.replies x.repliesUsed

/-- Separate allocations avoid any need to index by a private output length. -/
def rows (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat) :
    List (SP1Field × StreamBlock SP1Field) :=
  (output .stdout x.stdout).take m ++ (output .stderr x.stderr).take m ++ (rest c x).take m

/-- Test exactly the first omitted tag in each range. -/
def Fits (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat) : Prop :=
  omitted (output .stdout x.stdout) m = 0 ∧ omitted (output .stderr x.stderr) m = 0 ∧
    omitted (rest c x) m = 0

/-- Reject overflow using the first omitted tag in each public range. -/
def checkFits (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat) : Bool :=
  decide (omitted (output .stdout x.stdout) m = 0 ∧ omitted (output .stderr x.stderr) m = 0 ∧
    omitted (rest c x) m = 0)

theorem checkFits_iff (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat) :
    checkFits c x m = true ↔ Fits c x m := by
  simp only [checkFits, Fits, decide_eq_true_eq]

/-- The candidate count uses only the public limits, output and reply schedule.
The private reply cursor changes weights without moving any sites. -/
def capacity (c : BootClaim) (cap : AdviceCapacity) (m : Nat) : Nat :=
  2 * min m ((cap.output + 7) / 8) +
    min m (lastRows c.output c.publicInputs.replies (Vector.replicate _ 0)).length

theorem rows_length (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat) :
    (rows c x m).length = capacity c cap m := by
  simp only [rows, List.length_append, List.length_take, output, List.length_map, List.length_range,
    rest, lastRows, List.length_flatMap, gated, capacity, two_mul]

theorem length_le (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat) :
    (rows c x m).length ≤ 3 * m := by
  simp only [rows, List.length_append, List.length_take]
  omega

private theorem prefixes (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (valid : Advice.Valid x) :
    let s := BootStreamRows.streams c (Advice.endpoint c x)
    Prefix (output .stdout x.stdout) (blocks .stdout s.stdout) ∧
    Prefix (output .stderr x.stderr) (blocks .stderr s.stderr) ∧
    Prefix (rest c x) (lastBlocks s.publicOutput s.hooks) := by
  let d := Advice.endpoint c x
  obtain ⟨room, eq⟩ := (Advice.valid_iff c x).mp valid
  have out : x.stdout = ByteBuffer.pack cap.output d.stdout := congrArg Advice.stdout eq
  have err : x.stderr = ByteBuffer.pack cap.output d.stderr := congrArg Advice.stderr eq
  have mask : x.repliesUsed = Vector.ofFn (fun j => if j.val < d.consumed.val then 1 else 0) :=
    congrArg Advice.repliesUsed eq
  have le := Nat.le_of_lt_succ d.consumed.isLt
  rw [out, err]
  refine ⟨output_prefix _ room.2.2.1, output_prefix _ room.2.2.2,
    last_prefix c.output c.publicInputs.replies x.repliesUsed d.consumed.val le ?_⟩
  intro i
  rw [mask]
  by_cases h : i < c.publicInputs.replies.length
  · simp [ByteBuffer.read, h]
  · simp [ByteBuffer.read, h, show ¬i < d.consumed.val by omega]

theorem binary (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat)
    (valid : Advice.Valid x) : Binary (rows c x m) := by
  obtain ⟨a, b, d⟩ := prefixes c x valid
  rw [rows, binary_append, binary_append]
  exact ⟨⟨a.binary m, b.binary m⟩, d.binary m⟩

/-- A passing overflow check preserves the exact native sequence, including
the order of returned buffers within each consumed reply. -/
theorem selected_eq (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat)
    (valid : Advice.Valid x) (fit : Fits c x m) :
    selected (rows c x m) =
      dataBlocks (p := SP1Prime) (BootStreamRows.streams c (Advice.endpoint c x)) := by
  obtain ⟨a, b, d⟩ := prefixes c x valid
  rw [rows, selected_append, selected_append, a.selected_eq fit.1, b.selected_eq fit.2.1,
    d.selected_eq fit.2.2, native]

theorem fits_of_length_le (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) (m : Nat)
    (valid : Advice.Valid x)
    (space : (dataBlocks (p := SP1Prime) (BootStreamRows.streams c (Advice.endpoint c x))).length ≤ m) :
    Fits c x m := by
  obtain ⟨a, b, d⟩ := prefixes c x valid
  rw [Fits, a.omitted_iff, b.omitted_iff, d.omitted_iff]
  rw [native, List.length_append, List.length_append] at space
  omega

end SP1Clean.Export.BootBlockRows
