module

public import SP1Clean.Circuits.Channels.FinalMemoryRead
public import SP1Clean.Native.Operations.WordRangeCheck
public import SP1Clean.Native.Operations.FinalRegisterValue
public import ToClean.Air.StaticPayloadCells
import ToClean.Air.TableBuild
import SP1Clean.Math.WordEquality

/-! # The final register provider over a private word opening

The physical row number fixes the register index and eligibility. Each of the 32 words
is a first-match read from the shared register/RAM opening, with its public initial
register as fallback. The signed count is carried unchanged into the native channel.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.PrivateRegisterProvider
open Circuit Semantics FinalMemoryChange

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

/-- Four value limbs and the native field multiplicity at each register index. -/
abbrev Rows := ProvableVector (ProvablePair Word field) 32
/-- Private changed words paired with the proposed physical register rows. -/
abbrev Input (n : Nat) := ProvablePair (Opening n) Rows

/-- Native register location at a physical provider index. -/
@[expose] def location (i : Fin 32) : MemLoc := .reg (BitVec.ofNat 5 i.val)

private theorem address_lt (i : Fin 32) : (location i).busAddress < 2^48 := by
  have h := (BitVec.ofNat 5 i.val).isLt
  change (BitVec.ofNat 5 i.val).toNat < 2^48
  omega

/-- Open the final value of one physical register against the common edit vector. -/
@[expose] def rowCircuit (s : MemorySnapshot) (n : Nat) (i : Fin 32) : FormalAssertion (ZMod p) (Input n) :=
  let key : ReadKey (ZMod p) := (1,encode (location i))
  let initial : Word (ZMod p) := Word.ofBitVec64 (s.read (location i))
  ((Gadgets.AssocRead.check ReadKey 4 n).contramap (J := Input n)
    (fun x => ((x.1,(const (M := ReadKey) key,const (M := Word) initial)),(x.2[i.val].1,1)))
    (fun x => ((x.1,(key,initial)),(x.2[i.val].1,1)))
    (fun env x => by
      simp only [circuit_norm]
      rw [← getElem_eval_vector (α := ProvablePair Word field)]
      simp [circuit_norm])).conjunction
    (WordRangeCheck.circuit.contramap (fun x => x.2[i.val].1) (fun x => x.2[i.val].1)
      (fun env x => by
        simp only [circuit_norm]
        rw [← getElem_eval_vector (α := ProvablePair Word field)]
        simp only [circuit_norm]))

/-- Bind all native register values, including the rows with count zero. -/
@[expose] def circuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (Input n) :=
  FormalAssertion.all (List.ofFn (rowCircuit s n))

theorem assumptions (s : MemorySnapshot) {n : Nat} (x : Input n (ZMod p)) : (circuit s n).Assumptions x := by
  simp only [circuit,FormalAssertion.all_assumptions,List.forall_mem_ofFn_iff]
  exact fun _ => ⟨trivial,trivial⟩

theorem circuit_spec (s : MemorySnapshot) {n : Nat} (x : Input n (ZMod p)) :
    (circuit s n).Spec x ↔ ∀ i : Fin 32, read s x.1.toList (encode (location i)) = x.2[i.val].1 ∧
      Word.isU64 x.2[i.val].1 := by
  simp only [circuit,FormalAssertion.all_spec,List.forall_mem_ofFn_iff]
  apply forall_congr'
  intro i
  rw [FinalMemoryChange.read,List.lookup_append,Option.getD_or,sourceRows_read (p := p) s (location i) (address_lt i)]
  simp [rowCircuit,FormalAssertion.conjunction,FormalAssertion.contramap,Gadgets.AssocRead.check,
    WordRangeCheck.circuit,WordRangeCheck.Spec]

/-- At every physical index, acceptance binds the full canonical word to the native
register file interpreted from arbitrary private field cells. -/
theorem sound (s : MemorySnapshot) {n : Nat} {x : Input n (ZMod p)} (ok : (circuit s n).Spec x) (i : Fin 32) :
    x.2[i.val].1 = Word.ofBitVec64 ((s.applyPatch (x.1.toList.filterMap decodeSlot)).read (location i)) := by
  obtain ⟨same,range⟩ := (circuit_spec s x).mp ok i
  apply Word.eq_of_toBitVec64_eq range (Word.isU64_ofBitVec64 _)
  rw [← same,read_decodes s _ _ (address_lt i),Word.toBitVec64_ofBitVec64]

/-- All four canonical limbs at the 32 final register addresses. -/
@[expose] def values (t : MemorySnapshot) : ProvableVector Word 32 (ZMod p) :=
  Vector.ofFn fun i => Word.ofBitVec64 (t.read (location i))

/-- Attach the original signed multiplicity to each word in its physical position. -/
@[expose] def withCounts {R : Type} (words : ProvableVector Word 32 R) (counts : Vector R 32) : Rows R :=
  words.zip counts

/-- Populate each row with its complete native register value at the supplied count. -/
@[expose] def rows (t : MemorySnapshot) (counts : Vector (ZMod p) 32) : Rows (ZMod p) :=
  withCounts (values t) counts

/-- On a bound patch, the arithmetic witness determines the complete register vector. -/
theorem values_eq (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    {words : ProvableVector Word 32 (ZMod p)} {counts : Vector (ZMod p) 32}
    (ok : (circuit s n).Spec (slots.map encodeSlot,withCounts words counts)) : words = values t := by
  apply Vector.ext
  intro i hi
  have same := ((circuit_spec s _).mp ok ⟨i,hi⟩).1.symm
  simp only [withCounts,Vector.getElem_zip,values,Vector.getElem_ofFn] at same ⊢
  exact same.trans (read_encoded s t opened _ (address_lt ⟨i,hi⟩))

theorem complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (counts : Vector (ZMod p) 32) : (circuit s n).Spec (slots.map encodeSlot,rows t counts) := by
  apply (circuit_spec s _).mpr
  intro i
  simp only [rows,withCounts,values,Vector.getElem_zip,Vector.getElem_ofFn]
  exact ⟨read_encoded s t opened _ (address_lt i),Word.isU64_ofBitVec64 _⟩

/-- Physical arrays in the order expected by the native target-register table. -/
@[expose] def cells (rs : Rows (ZMod p)) : List (Array (ZMod p)) :=
  List.ofFn fun i : Fin 32 =>
    (toElements (M := ProvablePair (StaticTable.Entry RegisterSnapshotRow) field)
      (⟨⟨(i.val : ZMod p),rs[i.val].1⟩,1⟩,rs[i.val].2)).toArray

omit [Fact (2^17 < p)] in
/-- Every register publication has tag one. Its native eligibility equation therefore
holds at any signed count once these physical cells are installed. -/
theorem cells_constrained (t : MemorySnapshot) (rs : Rows (ZMod p)) (physical : Air.Flat.Table (ZMod p))
    (installed : physical.component = (FinalRegisterValue.membership t).component (FinalRegisterValue.membership_height_lt_uint64 t))
    (raw : physical.table = cells rs) : physical.Constraints := by
  let provider := (FinalRegisterValue.membership (p := p) t).component (FinalRegisterValue.membership_height_lt_uint64 t)
  intro row member
  rw [raw] at member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  let input : ProvablePair (StaticTable.Entry RegisterSnapshotRow) field (ZMod p) :=
    (⟨⟨(i.val : ZMod p),rs[i.val].1⟩,1⟩,rs[i.val].2)
  have valid := provider.buildRow_constraintsHold input physical.data (.empty _) (Or.inr rfl)
  rw [provider.buildRow_of_localLength_zero input physical.data (.empty _) rfl] at valid
  rw [installed]
  exact valid.1

private theorem fixed (t : MemorySnapshot) (i : Fin 32) :
    (FinalRegisterValue.membership (p := p) t).fixedEntry i.val =
      ⟨⟨i.val,Word.ofBitVec64 (t.read (location i))⟩,1⟩ := by
  let tab := FinalRegisterValue.membership (p := p) t
  have length : tab.length = 32 := t.registerTable_length
  have inside := i.isLt.trans_eq length.symm
  have atRow (j : Nat) (h : j < tab.length) :
      tab.row ⟨j,h⟩ = t.registerRow (BitVec.ofNat 5 j) := by
    change (t.registerTable (p := p)).row _ = _
    unfold MemorySnapshot.registerTable
    exact List.getElem_ofFn (f := fun k : Fin 32 => t.registerRow (p := p) (BitVec.ofNat 5 k.val)) (i := j) (by simpa [length] using h)
  have distinct (j : Nat) (prior : j < i.val) (h : j < tab.length) :
      tab.row ⟨j,h⟩ ≠ tab.row ⟨i.val,inside⟩ := by
    intro eq
    rw [atRow,atRow] at eq
    have indices := congrArg (fun r : RegisterSnapshotRow (ZMod p) => r.index.val) eq
    simp only [t.registerRow_index,BitVec.toNat_ofNat] at indices
    have bound := i.isLt
    omega
  change tab.fixedEntry i.val = _
  rw [tab.fixedEntry_of_fresh ⟨i.val,inside⟩ (fun j earlier => distinct j.val earlier j.isLt)]
  simp [atRow,MemorySnapshot.registerRow,location]

/-- Materializing the certified rows recovers all seven native fields in order. -/
theorem cells_rows (t : MemorySnapshot) (counts : Vector (ZMod p) 32) :
    cells (rows t counts) = (FinalRegisterValue.membership t).payloadCells counts.toList := by
  apply List.ext_getElem
  · simp [cells,StaticTable.payloadCells]
  · intro i hi _
    simp only [cells,List.length_ofFn] at hi
    simp only [cells,List.getElem_ofFn,StaticTable.payloadCells,List.getElem_mapIdx,Vector.getElem_toList]
    simp only [rows,withCounts,values,Vector.getElem_zip,Vector.getElem_ofFn]
    exact congrArg (fun entry => (toElements (M := ProvablePair (StaticTable.Entry RegisterSnapshotRow) field) (entry,counts[i])).toArray) (fixed t ⟨i,hi⟩).symm

/-- Any satisfying field assignment materializes the native table of its decoded register
file, with precisely the submitted counts. This also covers repeated and inactive word slots. -/
theorem cells_of_spec (s : MemorySnapshot) {n : Nat} {x : Input n (ZMod p)} (ok : (circuit s n).Spec x) :
    cells x.2 = (FinalRegisterValue.membership (s.applyPatch (x.1.toList.filterMap decodeSlot))).payloadCells
      (x.2.map Prod.snd).toList := by
  let t := s.applyPatch (x.1.toList.filterMap decodeSlot)
  have same : x.2 = rows t (x.2.map Prod.snd) := by
    apply Vector.ext
    intro i hi
    apply Prod.ext
    · simpa only [rows,withCounts,values,Vector.getElem_zip,Vector.getElem_ofFn] using sound s ok ⟨i,hi⟩
    · simp only [rows,withCounts,Vector.getElem_zip,Vector.getElem_map]
  exact (congrArg cells same).trans (cells_rows t _)

end SP1Clean.Export.PrivateRegisterProvider
