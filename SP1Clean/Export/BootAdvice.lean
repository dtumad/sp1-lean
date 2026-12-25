module

public import ToClean.Gadgets.ByteChunks
public import SP1Clean.FormalModel.BootEditFrame
public import SP1Clean.Native.Operations.WordRangeCheck
public import SP1Clean.Math.WordEncoding
import SP1Clean.Math.WordEquality

/-! # Private boot streams and control fields at public capacities

One position per byte and one per buffer are sufficient for each FIFO, even
when the hint is empty. The reply cursor is a prefix of the public reply list.
The other control data are two 64-bit words and one Boolean.
-/

public section

open Clean

namespace SP1Clean.Export.BootExecution
open Circuit Gadgets Semantics Machine FormalModel BootClaim

/-- Every byte of the boot advice has a canonical representative in the SP1 field. -/
theorem byte_lt : 2 ^ 8 < SP1Prime := by decide

/-- Each queue has a separate copy of the same public capacity. The two
output streams also have independent contents at one public byte bound. -/
structure AdviceCapacity where
  /-- Number of data and start positions per queue. -/
  queue : Nat
  /-- Byte positions per output stream. -/
  output : Nat

/-- Physical assignment outside the memory opening and registered tables. -/
@[ext] structure Advice (cap : AdviceCapacity) (replies : Nat) (F : Type) where
  /-- Private suffix after any public hints. -/
  source : ByteChunks.Input cap.queue F
  /-- Terminal queue, including any replies from the host. -/
  target : ByteChunks.Input cap.queue F
  /-- Standard output. -/
  stdout : ByteBuffer.Input cap.output F
  /-- Standard error. -/
  stderr : ByteBuffer.Input cap.output F
  /-- The public reply cursor. -/
  repliesUsed : Vector F replies
  /-- Saved successor PC. -/
  nextPC : Word F
  /-- Instruction counter in Sail. -/
  retired : Word F
  /-- Retirement flag. -/
  increment : F
deriving ProvableStruct, DecidableEq

namespace Advice

variable {c : BootClaim} {cap : AdviceCapacity}

/-- Storage consumed by a semantic boundary. -/
@[expose] def Fits (cap : AdviceCapacity) (hs : List Bytes) (d : EndpointData c) :=
  ByteChunks.cost hs ≤ cap.queue ∧ ByteChunks.cost d.remainingHints ≤ cap.queue ∧
    d.stdout.length ≤ cap.output ∧ d.stderr.length ≤ cap.output

instance (hs : List Bytes) (d : EndpointData c) : Decidable (Fits cap hs d) := by
  unfold Fits
  infer_instance

/-- Populate all eight ranges once. -/
@[expose] def pack (cap : AdviceCapacity) (hs : List Bytes) (d : EndpointData c) :
    Advice cap c.publicInputs.replies.length SP1Field :=
  ⟨ByteChunks.pack cap.queue hs, ByteChunks.pack cap.queue d.remainingHints,
    ByteBuffer.pack cap.output d.stdout, ByteBuffer.pack cap.output d.stderr,
    Vector.ofFn fun i => if i.val < d.consumed.val then 1 else 0,
    Word.ofBitVec64 d.nextPC, Word.ofBitVec64 d.retired, if d.increment then 1 else 0⟩

/-- Decode the endpoint once. The cursor controls both requests and replies. -/
@[expose] def endpoint (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) : EndpointData c :=
  ⟨x.nextPC.toBitVec64, x.retired.toBitVec64, decide (x.increment = 1), ByteChunks.opened x.target,
    ⟨PrefixMask.length x.repliesUsed, Nat.lt_succ_of_le (by
      unfold PrefixMask.length
      exact List.countP_le_length.trans (by simp))⟩,
    ByteBuffer.opened x.stdout, ByteBuffer.opened x.stderr⟩

theorem unpack {hs : List Bytes} {d : EndpointData c} (room : Fits cap hs d) :
    ByteChunks.opened (pack cap hs d).source = hs ∧ endpoint c (pack cap hs d) = d := by
  refine ⟨ByteChunks.opened_pack byte_lt room.1, ?_⟩
  have used : PrefixMask.length (pack cap hs d).repliesUsed = d.consumed.val :=
    PrefixMask.count_eq _ (Nat.le_of_lt_succ d.consumed.isLt) fun i => by simp [pack]
  unfold endpoint
  conv => rhs; change EndpointData.mk d.nextPC d.retired d.increment d.remainingHints d.consumed d.stdout d.stderr
  congr 1
  · exact Word.toBitVec64_ofBitVec64 _
  · exact Word.toBitVec64_ofBitVec64 _
  · change decide ((if d.increment then (1 : SP1Field) else 0) = 1) = d.increment
    cases d.increment <;> simp
  · exact ByteChunks.opened_pack byte_lt room.2.1
  · exact Fin.ext used
  · exact ByteBuffer.opened_pack byte_lt room.2.2.1
  · exact ByteBuffer.opened_pack byte_lt room.2.2.2

/-- The checks share the same opening across all uses of each stream. -/
@[expose] def Valid {replies : Nat} (x : Advice cap replies SP1Field) : Prop :=
  (ByteChunks.circuit cap.queue byte_lt).Spec x.source ∧
  (ByteChunks.circuit cap.queue byte_lt).Spec x.target ∧
  (ByteBuffer.circuit cap.output byte_lt).Spec x.stdout ∧
  (ByteBuffer.circuit cap.output byte_lt).Spec x.stderr ∧
  (PrefixMask.circuit replies).Spec x.repliesUsed ∧
  WordRangeCheck.circuit.Spec x.nextPC ∧ WordRangeCheck.circuit.Spec x.retired ∧
  x.increment * (x.increment - 1) = 0

/-- A single assertion over public dimensions. All consumers of streams, control
words and host counters refer to fields of the same advice assignment. -/
@[expose] def circuit (cap : AdviceCapacity) (replies : Nat) : FormalAssertion SP1Field (Advice cap replies) where
  main x := do
    assertion (ByteChunks.circuit cap.queue byte_lt) x.source
    assertion (ByteChunks.circuit cap.queue byte_lt) x.target
    assertion (ByteBuffer.circuit cap.output byte_lt) x.stdout
    assertion (ByteBuffer.circuit cap.output byte_lt) x.stderr
    assertion (PrefixMask.circuit replies) x.repliesUsed
    assertion WordRangeCheck.circuit x.nextPC
    assertion WordRangeCheck.circuit x.retired
    assertZero (x.increment * (x.increment - 1))
  Spec := Valid
  soundness := by
    circuit_proof_start [ByteChunks.circuit, ByteBuffer.circuit, PrefixMask.circuit,
      WordRangeCheck.circuit, WordRangeCheck.Assumptions]
    exact h_holds
  completeness := by
    circuit_proof_start [ByteChunks.circuit, ByteBuffer.circuit, PrefixMask.circuit,
      WordRangeCheck.circuit, WordRangeCheck.Assumptions]
    exact h_spec

theorem valid_pack {hs : List Bytes} {d : EndpointData c} (room : Fits cap hs d) :
    Valid (pack cap hs d) := by
  refine ⟨⟨hs, room.1, rfl⟩, ⟨_, room.2.1, rfl⟩, ⟨_, room.2.2.1, rfl⟩, ⟨_, room.2.2.2, rfl⟩,
    ⟨d.consumed.val, Nat.le_of_lt_succ d.consumed.isLt, fun i => by simp [pack]⟩,
    Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _, ?_⟩
  cases flag : d.increment <;> simp [pack, flag]

/-- Every accepted field vector is the unique encoding of its decoded streams,
two words and reply cursor. This is also a direct decision procedure for the
conjunction of circuit specifications. -/
theorem valid_iff (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) :
    Valid x ↔
      Fits cap (ByteChunks.opened x.source) (endpoint c x) ∧
      x = pack cap (ByteChunks.opened x.source) (endpoint c x) := by
  constructor
  · rintro ⟨⟨hs, hcap, heq⟩, ⟨ts, tcap, teq⟩, ⟨out, ocap, oeq⟩, ⟨err, ecap, eeq⟩,
      ⟨k, room, mask⟩, next, last, flag⟩
    have eq : ByteChunks.opened x.source = hs := by rw [heq, ByteChunks.opened_pack byte_lt hcap]
    have used := PrefixMask.count_eq _ room mask
    have cursor : x.repliesUsed = Vector.ofFn (fun i => if i.val < k then (1 : SP1Field) else 0) := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn]
      exact mask ⟨i, hi⟩
    have word (w : Word SP1Field) (good : Word.isU64 w) :
        w = Word.ofBitVec64 w.toBitVec64 := Word.eq_of_toBitVec64_eq good
          (Word.isU64_ofBitVec64 _) (Word.toBitVec64_ofBitVec64 _).symm
    have inc : x.increment = if decide (x.increment = 1) then 1 else 0 := by
      rcases IsBool.iff_mul_sub_one.mpr flag with h | h <;> simp [h]
    simp only [eq, endpoint, used, teq, oeq, eeq, ByteChunks.opened_pack byte_lt tcap,
      ByteBuffer.opened_pack byte_lt ocap, ByteBuffer.opened_pack byte_lt ecap]
    refine ⟨⟨hcap, tcap, ocap, ecap⟩, ?_⟩
    exact Advice.ext heq teq oeq eeq cursor (word _ next) (word _ last) inc
  · rintro ⟨room, eq⟩
    exact eq.symm ▸ valid_pack room

/-- Execute the structural checks by canonical re-encoding. -/
@[expose] def check (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) : Bool :=
  decide (Fits cap (ByteChunks.opened x.source) (endpoint c x) ∧
    x = pack cap (ByteChunks.opened x.source) (endpoint c x))

theorem check_iff (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field) :
    check c x = true ↔ Valid x := by
  rw [check, decide_eq_true_eq, valid_iff]

end Advice

end SP1Clean.Export.BootExecution
