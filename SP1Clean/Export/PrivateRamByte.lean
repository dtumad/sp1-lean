module

public import SP1Clean.Circuits.Channels.FinalMemoryRead
public import SP1Clean.Proofs.Operations.AddressDiv8
import SP1Clean.Math.WordEquality
public import ToClean.Air.FiniteMembership
import Mathlib.Tactic.IntervalCases

/-! # Byte reads of a private final-memory opening

The request uses the same four address limbs as the native interval provider. The address
divider authenticates the aligned RAM key and byte lane. A private eight-byte decomposition
is checked against the first matching word in the opening over the public source.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamByte
open Circuit Semantics FinalMemoryChange

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

local instance : Fact (2 < p) := ⟨by have := Fact.out (p := 2^17 < p); omega⟩

/-- The physical query address and claimed byte, with eight private bytes for its aligned word. -/
structure Probe (F : Type) where
  /-- Full four-limb address from the query. -/
  address : Word F
  /-- The value claimed at this byte address. -/
  value : F
  /-- Little-endian decomposition of the word at the aligned address. -/
  octets : Vector F 8
deriving ProvableStruct
provable_struct_eval_lemmas Probe

/-- The authenticated sparse opening and a byte query. -/
abbrev Input (n : Nat) := ProvablePair (Opening n) Probe

/-- RAM location of the word containing a byte at address `a`. -/
@[expose] def cell (a : Nat) : MemLoc := .ram (BitVec.ofNat 61 (a / 8))

private theorem cell_address {a : Nat} (h : a < 2^48) :
    (cell a).busAddress = a / 8 * 8 := by
  simp only [cell, MemLoc.busAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a / 8 < 2^61)]

/-- Position of the byte in its little-endian word. -/
@[expose] def lane (a : Nat) : Fin 8 := ⟨a % 8,Nat.mod_lt _ (by decide)⟩

/-- The four address limbs must be canonical and inside RAM, and the eight private bytes
must encode the word selected by the opening. -/
@[expose] def Valid (s : MemorySnapshot) {n : Nat} (x : Input n (ZMod p)) : Prop :=
  let a := Word.toNat x.2.address
  Word.isU64 x.2.address ∧ a < 2^48 ∧
    (∀ i : Fin 8, x.2.octets[i].val < 256) ∧
    read s x.1.toList (encode (cell a)) = Word.ofBytes x.2.octets ∧
    x.2.value = x.2.octets[lane a]

private theorem rounded_key {x : AddressDiv8.Inputs (ZMod p)} {out : AddressDiv8.Output (ZMod p)}
    (h : AddressDiv8.Spec x out) : (⟨1,out.rounded⟩ : Key (ZMod p)) = encode (cell (Word.toNat x.value)) := by
  congr 1
  apply Word.eq_of_toBitVec64_eq h.2.2.2.2.2.1 (Word.isU64_ofBitVec64 _)
  rw [Word.toBitVec64_ofBitVec64]
  change BitVec.ofNat 64 (Word.toNat out.rounded) = BitVec.ofNat 64 (cell _).busAddress
  rw [cell_address h.2.1, h.2.2.2.2.2.2]

/-- Pair a proposed byte with its index in the eight-entry lookup. -/
@[expose] def laneInput {R : Type} (numeral : Nat → R) (k byte : R) (bs : Vector R 8) :
    Air.Flat.FiniteLookup.Input 2 8 R := (#v[k,byte],Vector.ofFn fun i : Fin 8 => #v[numeral i.val,bs[i]])

private theorem lane_spec (k byte : ZMod p) (bs : Vector (ZMod p) 8) {a : Nat} (eq : k.val = a % 8) :
    (Air.Flat.FiniteLookup.circuit (F := ZMod p) 2 8).Spec (laneInput Nat.cast k byte bs) ↔ byte = bs[lane a] := by
  change #v[k,byte] ∈ (Vector.ofFn _).toList ↔ _
  rw [Vector.toList_ofFn, List.mem_ofFn]
  have hp := Fact.out (p := 2^17 < p)
  constructor
  · rintro ⟨i, same⟩
    have hi := i.isLt
    have first := congrArg (fun xs : Vector (ZMod p) 2 => xs[0]) same
    change (i.val : ZMod p) = k at first
    have index : i = lane a := Fin.ext (by
      have := congrArg ZMod.val first
      rwa [ZMod.val_natCast_of_lt (by omega : i.val < p),eq] at this)
    exact index ▸ (congrArg (fun xs : Vector (ZMod p) 2 => xs[1]) same).symm
  · intro same
    refine ⟨lane a,?_⟩
    have first : ((lane a).val : ZMod p) = k := by rw [← ZMod.natCast_zmod_val k, eq]; rfl
    simp only [first,same]

omit [Fact (2^17 < p)] in
private theorem eval_lanes (env : Environment (ZMod p)) (k b : Expression (ZMod p)) (bs : Var (fields 8) (ZMod p)) :
    eval env (laneInput (fun i => .const (i : ZMod p)) k b bs) =
      laneInput Nat.cast (env k) (env b) (eval env bs) := by
  apply Prod.ext
  · simp [laneInput,circuit_norm]
  · apply Vector.ext
    intro i hi
    simp only [laneInput, circuit_norm]

omit [Fact (2^17 < p)] in
private theorem eval_word (env : Environment (ZMod p)) (bs : Vector (Expression (ZMod p)) 8) :
    eval env (Word.ofBytes bs) = Word.ofBytes (eval env bs) := by
  ext i hi
  interval_cases i <;> simp only [Word.ofBytes,circuit_norm]

/-- An arithmetic assertion over the public source and fixed change capacity. Clean computes
the division witnesses from the address limbs in its serializable witness IR. -/
@[expose] def circuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (Input n) where
  main x := do
    let a := x.2.address
    let q ← witnessVector 3 (.lit (.ofFn fun i : Fin 3 => (a[i.val].val / (8 : Nat)).toField))
    let d ← AddressDiv8.circuit ⟨a,q⟩
    assertion (readCircuit s n) (x.1,(⟨1,d.rounded⟩,(Word.ofBytes x.2.octets,1)))
    assertion (Air.Flat.FiniteLookup.circuit 2 8)
      (laneInput (fun i => .const (i : ZMod p)) d.remainder x.2.value x.2.octets)
    Circuit.forEach x.2.octets fun b => assertion (Gadgets.ToBits.rangeCheck 8 (by have := Fact.out (p := 2^17 < p); omega)) b
  computableWitnesses := by computable_witnesses [laneInput, Word.ofBytes, AddressDiv8.circuit, AddressDiv8.Inputs.output, AddressDiv8.Inputs.rest]
  Spec := Valid s
  soundness := by
    circuit_proof_start [AddressDiv8.circuit, Gadgets.ToBits.rangeCheck, readCircuit_spec, eval_lanes, eval_word]
    subst input
    obtain ⟨divided,word,selected,bounds⟩ := h_holds
    refine ⟨⟨divided.1,divided.2.1,bounds,?_,?_⟩, Or.inr trivial, Or.inr trivial⟩
    · simpa only [rounded_key divided] using word trivial (by simp)
    · exact (lane_spec _ _ _ divided.2.2.2.2.1).mp (selected trivial)
  completeness := by
    circuit_proof_start [AddressDiv8.circuit, Gadgets.ToBits.rangeCheck, readCircuit_spec, eval_lanes, eval_word]
    subst input
    obtain ⟨word,within,bounds,readEq,byte⟩ := h_spec
    obtain ⟨quotients,divides⟩ := h_env
    have ready : AddressDiv8.ProverAssumptions ⟨(ProvableStruct.Clean.eval env.toEnvironment input_var.2).address, Vector.mapRange 3 (fun i => env.get (i₀ + i))⟩ := by
      refine ⟨word,within,?_⟩
      congr 1
      ext i hi
      simp only [Vector.getElem_mapRange, Vector.getElem_ofFn]
      rw [quotients ⟨i,hi⟩]
      have small : ((ProvableStruct.Clean.eval env.toEnvironment input_var.2).address[i]).val < 2^16 := word ⟨i,by omega⟩
      rw [Nat.mod_eq_of_lt (by omega :
        ((ProvableStruct.Clean.eval env.toEnvironment input_var.2).address[i]).val < 2^64)]
    have divided := divides ready
    refine ⟨ready, ⟨trivial, fun _ => ?_⟩, ⟨trivial,?_⟩, bounds⟩
    · simpa only [rounded_key divided] using readEq
    · exact (lane_spec _ _ _ divided.2.2.2.2.1).mpr byte

private theorem cell_read (t : MemorySnapshot) {a : Nat} (h : a < 2^48) :
    t.read (cell a) = t.memory.readWord (a / 8 * 8) := by
  simp only [cell,MemorySnapshot.read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a / 8 < 2^61)]

private theorem cell_bound {a : Nat} (h : a < 2^48) : (cell a).busAddress < 2^48 := by
  rw [cell_address h]
  omega

private theorem byte_index (a : Nat) : a / 8 * 8 + (lane a).val = a := by
  change a / 8 * 8 + a % 8 = a
  omega

private theorem byte_of_word (t : MemorySnapshot) {a : Nat} (within : a < 2^48)
    (bs : Vector (ZMod p) 8) (bounds : ∀ i : Fin 8, bs[i].val < 256)
    (packed : Word.toBitVec64 (Word.ofBytes bs) = t.read (cell a)) :
    bs[lane a] = ((t.memory.read a).toNat : ZMod p) := by
  rw [Word.toBitVec64_ofByteFields _ bounds,cell_read _ within] at packed
  have h := congrArg (fun w : BitVec 64 => w.extractLsb' (8 * (lane a).val) 8) packed
  rw [Word.bytesValue_extract,ByteMemory.readWord_byte,byte_index] at h
  simp only [Fin.getElem_fin,Vector.getElem_map] at h
  rw [← h,BitVec.toNat_ofNat]
  change bs[(lane a).val] = ((bs[(lane a).val].val % 256 : Nat) : ZMod p)
  rw [Nat.mod_eq_of_lt (show bs[(lane a).val].val < 256 from bounds _),ZMod.natCast_zmod_val]

/-- Every accepted read is the byte at the physical query address in the decoded native RAM.
This applies to arbitrary field openings, including overwritten keys, register keys and padding. -/
theorem sound (s : MemorySnapshot) {n : Nat} {x : Input n (ZMod p)} (checked : (circuit s n).Spec x) :
    Word.isU64 x.2.address ∧ Word.toNat x.2.address < 2^48 ∧
      x.2.value = (((s.applyPatch (x.1.toList.filterMap decodeSlot)).memory.read (Word.toNat x.2.address)).toNat : ZMod p) := by
  obtain ⟨address,within,octets,word,value⟩ := checked
  refine ⟨address,within,?_⟩
  have decoded := read_decodes s x.1.toList _ (cell_bound within)
  rw [word] at decoded
  exact value.trans (byte_of_word _ within _ octets decoded)

/-- Canonical private auxiliary bytes for an honest query. The original address limbs
remain the circuit input. -/
@[expose] def populate (t : MemorySnapshot) (address : Word (ZMod p)) : Probe (ZMod p) :=
  let a := Word.toNat address
  ⟨address, ((t.memory.read a).toNat : ZMod p),
    (t.memory.wordBytes (a / 8 * 8)).map (fun b => (b.toNat : ZMod p))⟩

/-- At every canonical address in RAM, the honest fixed-capacity opening supplies a passing
byte query for the original target, including addresses absent from its sparse history. -/
theorem complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (address : Word (ZMod p)) (canonical : Word.isU64 address) (within : Word.toNat address < 2^48) :
    (circuit s n).Spec (slots.map encodeSlot,populate t address) := by
  let a := Word.toNat address
  have hp := Fact.out (p := 2^17 < p)
  refine ⟨canonical,within,?_,?_,?_⟩
  · intro i
    let b := (t.memory.wordBytes (a / 8 * 8))[i]
    change ((Vector.map (fun b : BitVec 8 => (b.toNat : ZMod p)) _)[i]).val < 256
    simp only [Fin.getElem_fin,Vector.getElem_map]
    change (b.toNat : ZMod p).val < 256
    rw [ZMod.val_natCast_of_lt (show b.toNat < p by have := b.isLt; omega)]
    exact b.isLt
  · change read s (slots.map encodeSlot).toList (encode (cell a)) = Word.ofBytes ((t.memory.wordBytes (a / 8 * 8)).map _)
    rw [read_encoded s t opened _ (cell_bound within),cell_read _ within]
    apply Word.eq_of_toBitVec64_eq (Word.isU64_ofBitVec64 _) (Word.ofBytes_isU64 _)
    rw [Word.toBitVec64_ofBitVec64,Word.toBitVec64_ofBytes]
    rfl
  · change ((t.memory.read a).toNat : ZMod p) = (Vector.map _ (t.memory.wordBytes (a / 8 * 8)))[lane a]
    simp only [Vector.getElem_map, ByteMemory.wordBytes, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [byte_index]

/-- The language at a fixed physical address and claimed byte, after hiding the auxiliary
octets. The assertion's setup is independent of the honest target and the requested address. -/
theorem language_iff (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (address : Word (ZMod p)) (byte : ZMod p) :
    (∃ bs, (circuit s n).Spec (slots.map encodeSlot,⟨address,byte,bs⟩)) ↔
      Word.isU64 address ∧ Word.toNat address < 2^48 ∧ byte = ((t.memory.read (Word.toNat address)).toNat : ZMod p) := by
  constructor
  · rintro ⟨bs,checked⟩
    obtain ⟨canonical,within,bounded,readEq,selected⟩ := checked
    refine ⟨canonical,within,?_⟩
    rw [read_encoded s t opened _ (cell_bound within)] at readEq
    exact selected.trans (byte_of_word t within bs bounded
      ((congrArg Word.toBitVec64 readEq).symm.trans (Word.toBitVec64_ofBitVec64 _)))
  · rintro ⟨canonical,within,rfl⟩
    exact ⟨_,complete s t opened address canonical within⟩

end SP1Clean.Export.PrivateRamByte
