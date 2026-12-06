import SP1Clean.Export.PrivateRamInterior
import SP1Clean.Export.PrivateRamWindow

/-! # Fixed-setup membership in the native target RAM interval table

The verifier takes the sorted public source change points followed by nine addresses
per private word slot. Equalities bind the requested addresses of all cut tests to
this schedule. Register and empty slots contribute harmless additional checks.
-/

namespace SP1Clean.Export.PrivateRamInterval
open Circuit Semantics FinalMemoryChange PrivateRamByte

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

/-- The original change points depend only on the verifier's public source. -/
def sourcePoints (s : MemorySnapshot) := (s.memory.changePoints (2^48)).sort

/-- Number of candidate queries in the fixed verifier. -/
def count (s : MemorySnapshot) (n : Nat) := (sourcePoints s).length + n * 9

/-- The same physical row, word slots and change queries feed all constituent assertions. -/
abbrev Input (s : MemorySnapshot) (n : Nat) := ProvablePair (EndsInput n) (ProvableVector Exclusion (count s n))

private def publicIndex (s : MemorySnapshot) (n : Nat) (i : Fin (sourcePoints s).length) : Fin (count s n) :=
  ⟨i.val, by unfold count; omega⟩

private def wordIndex (s : MemorySnapshot) {n : Nat} (k : Fin n) (i : Fin 9) : Fin (count s n) :=
  ⟨(sourcePoints s).length + k.val * 9 + i.val, by have := k.isLt; have := i.isLt; unfold count; omega⟩

private def atWindow {R : Type} (s : MemorySnapshot) {n : Nat} (k : Fin n) (x : Input s n R) : Window R :=
  (x.1.1[k.val].1.2.address,Vector.ofFn fun i => x.2[(wordIndex s k i).val].cut.point)

omit [Fact (2^17 < p)] in
private theorem eval_window (s : MemorySnapshot) {n : Nat} (k : Fin n) (env : Environment (ZMod p))
    (x : Var (Input s n) (ZMod p)) : eval env (atWindow s k x) = atWindow s k (eval env x) := by
  apply Prod.ext
  · simp only [atWindow,circuit_norm]
    rw [← getElem_eval_vector (α := Entry)]
    simp only [circuit_norm]
  · apply Vector.ext
    intro i hi
    simp only [atWindow,circuit_norm]

private def checkPublic (s : MemorySnapshot) (n : Nat) (i : Fin (sourcePoints s).length) :
    FormalAssertion (ZMod p) (Input s n) :=
  let j := publicIndex s n i
  let addr := pointWord (p := p) (sourcePoints s)[i.val]
  (Gadgets.Equality.circuit Word).contramap (J := Input s n)
    (fun x => (x.2[j.val].cut.point,const (M := Word) addr))
    (fun x => (x.2[j.val].cut.point,addr)) (fun env x => by
      simp [circuit_norm])

private def scheduleCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (Input s n) :=
  (FormalAssertion.all (List.ofFn (checkPublic s n))).conjunction
    (FormalAssertion.all (List.ofFn fun k : Fin n => windowCircuit.contramap
      (atWindow s k) (atWindow s k) (eval_window s k)))

/-- Arithmetic membership assertion for the complete nine-field payload. Setup depends only
on the public source memory and the number of change slots. -/
def circuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (Input s n) :=
  (batchCircuit s n (count s n)).conjunction (scheduleCircuit s n)

private theorem schedule_spec (s : MemorySnapshot) {n : Nat} (x : Input s n (ZMod p)) :
    (scheduleCircuit s n).Spec x ↔
      (∀ i : Fin (sourcePoints s).length, x.2[(publicIndex s n i).val].cut.point = pointWord (sourcePoints s)[i.val]) ∧
      ∀ k : Fin n, windowCircuit.Spec (atWindow s k x) := by
  simp only [scheduleCircuit,FormalAssertion.conjunction,FormalAssertion.all_spec,List.forall_mem_ofFn_iff]
  rfl

/-- No provider validity, promise about coverage, or external range assertion is assumed. -/
theorem assumptions (s : MemorySnapshot) {n : Nat} (x : Input s n (ZMod p)) : (circuit s n).Assumptions x := by
  refine ⟨batch_assumptions s x,?_,?_⟩
  · apply (FormalAssertion.all_assumptions ..).mpr
    simp only [List.forall_mem_ofFn_iff]
    intro i
    trivial
  · apply (FormalAssertion.all_assumptions ..).mpr
    simp only [List.forall_mem_ofFn_iff]
    intro k
    exact window_assumptions _

private theorem decoded_address {r : Entry (ZMod p)} {c : RamCell} {v : BitVec 64}
    (h : decodeSlot r = some (.ram c,v)) : Word.toNat r.1.2.address = c.toNat * 8 := by
  unfold decodeSlot at h
  split at h
  next valid =>
    have loc : decode r.1.2 = .ram c := congrArg Prod.fst (Option.some.inj h)
    have key := valid.2.symm
    rw [loc] at key
    rw [congrArg Key.address key]
    exact endpoint_toNat _ (by change c.toNat * 8 < 2^64; have := c.isLt; omega)
  next => contradiction

private theorem covered (s : MemorySnapshot) {n : Nat} (x : Input s n (ZMod p)) (bound : (scheduleCircuit s n).Spec x)
    {a : Nat} (cut : a ∈ (s.applyPatch (x.1.1.toList.filterMap decodeSlot)).memory.changePoints (2^48)) :
    ∃ i : Fin (count s n), Word.toNat x.2[i.val].cut.point = a := by
  obtain ⟨pub,windows⟩ := (schedule_spec s x).mp bound
  have inside := ((ByteMemory.mem_changePoints ..).mp cut).2.1
  rcases List.mem_append.mp (MemorySnapshot.patch_change_mem s _ _ a cut) with src | edits
  · obtain ⟨i,hi,atIndex⟩ := List.mem_iff_getElem.mp src
    let j : Fin (sourcePoints s).length := ⟨i,hi⟩
    refine ⟨publicIndex s n j,?_⟩
    rw [pub]
    change Word.toNat (pointWord (p := p) (sourcePoints s)[i]) = a
    change (sourcePoints s)[i] = a at atIndex
    rw [atIndex]
    exact endpoint_toNat _ (by omega)
  · obtain ⟨⟨loc,v⟩,present,edge⟩ := List.mem_flatMap.mp edits
    obtain ⟨slot,member,decoded⟩ := List.mem_filterMap.mp present
    obtain ⟨k,hk,atSlot⟩ := List.mem_iff_getElem.mp member
    have kn : k < n := by simpa using hk
    let key : Fin n := ⟨k,kn⟩
    have source : x.1.1[k] = slot := atSlot
    cases loc with
    | reg _ => contradiction
    | ram cell =>
      obtain ⟨j,hj,address⟩ := List.mem_map.mp edge
      let lane : Fin 9 := ⟨j,List.mem_range.mp hj⟩
      have eq := window_point (windows key) lane
      simp only [atWindow,Fin.getElem_fin,Vector.getElem_ofFn] at eq
      refine ⟨wordIndex s key lane,?_⟩
      change Word.toNat _ = Word.toNat x.1.1[k].1.2.address + j at eq
      rw [source,decoded_address decoded,address] at eq
      exact eq

/-- Any accepted private certificate represents an actual eligible row of the original
native target RAM table, including its maximal zero gaps. -/
theorem sound (s : MemorySnapshot) {n : Nat} {x : Input s n (ZMod p)} (ok : (circuit s n).Spec x) :
    ((s.applyPatch (x.1.1.toList.filterMap decodeSlot)).memory.fixedTable (2^48)).Spec x.1.2.row := by
  apply (native_iff_noInterior s ok.1.1).mpr
  intro a cut inside
  obtain ⟨i,eq⟩ := covered s x ok.2 cut
  have rejects := batch_excludes s ok.1 i
  simp only [Fin.getElem_fin,eq] at rejects
  exact rejects cut inside

private def base : Option (MemLoc × BitVec 64) → Nat
  | none => 0
  | some e => e.1.busAddress

omit [Fact (2^17 < p)] in
private theorem encoded_base (e : Option (MemLoc × BitVec 64)) :
    (encodeSlot (p := p) e).1.2.address = pointWord (base e) := by
  cases e <;> rfl

private theorem base_room {s t : MemorySnapshot} {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (k : Fin n) : base slots[k.val] + 8 ≤ 2^48 := by
  cases h : slots[k.val] with
  | none => decide
  | some e =>
    have slot : some e ∈ slots.toList := List.mem_iff_getElem.mpr ⟨k.val,by simp,h⟩
    have member : e ∈ s.patch t := MemorySnapshot.openPatch?_entries opened ▸ List.mem_filterMap.mpr ⟨some e,slot,rfl⟩
    obtain ⟨q,hq,same⟩ := List.mem_map.mp member
    subst e
    have within := ((MemorySnapshot.mem_changes_iff s t q).mp hq).1
    cases q with
    | reg i => change i.toNat + 8 ≤ 2^48; have := i.isLt; omega
    | ram c => change c.toNat * 8 + 8 ≤ 2^48; change c.toNat * 8 < 2^48 at within; omega

/-- Public boundaries, then nine consecutive addresses for every slot, including padding.
The verifier constrains this sequence in the arithmetic assignment. -/
def schedule (s : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n) :
    Vector Nat (count s n) := Vector.ofFn fun i =>
  let m := (sourcePoints s).length
  if early : i.val < m then (sourcePoints s)[i.val] else
    let j := i.val - m
    let k : Fin n := ⟨j/9,by have h := i.isLt; change i.val < m + n*9 at h; dsimp [j]; omega⟩
    base slots[k.val] + (j%9)

private theorem schedule_source (s : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (i : Fin (sourcePoints s).length) : (schedule s slots)[(publicIndex s n i).val] = (sourcePoints s)[i.val] := by
  simp only [schedule,Vector.getElem_ofFn,publicIndex,dite_eq_left i.isLt]

private theorem schedule_word (s : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (k : Fin n) (j : Fin 9) : (schedule s slots)[(wordIndex s k j).val] = base slots[k.val] + j.val := by
  have hj := j.isLt
  simp only [schedule,Vector.getElem_ofFn,wordIndex,dite_eq_right (by omega : ¬ (sourcePoints s).length + k.val*9+j.val < (sourcePoints s).length)]
  have index : ((sourcePoints s).length + k.val * 9 + j.val - (sourcePoints s).length) / 9 = k.val := by omega
  have offset : ((sourcePoints s).length + k.val * 9 + j.val - (sourcePoints s).length) % 9 = j.val := by omega
  simp only [index,offset]

private theorem schedule_bound (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (i : Fin (count s n)) : (schedule s slots)[i] ≤ 2^48 := by
  simp only [Fin.getElem_fin,schedule,Vector.getElem_ofFn]
  split
  next early =>
    have member := List.mem_iff_getElem.mpr ⟨i.val,early,(rfl : (sourcePoints s)[i.val] = _)⟩
    have cut : (sourcePoints s)[i.val] ∈ s.memory.changePoints (2^48) := (Finset.mem_sort ..).mp member
    exact ((ByteMemory.mem_changePoints ..).mp cut).2.1.le
  next late =>
    let k : Fin n := ⟨(i.val - (sourcePoints s).length)/9,by have h := i.isLt; unfold count at h; omega⟩
    have room := base_room opened k
    change base slots[k.val] + _ ≤ 2^48
    omega

/-- Construct all private interval witnesses from the actual native row and opening. -/
def populate (s t : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (r : MemoryInterval) : Input s n (ZMod p) :=
  ((slots.map encodeSlot,populateEnds t r),(schedule s slots).map (populateExclusion t r))

/-- Every eligible native row of every honestly opened target satisfies this fixed assertion. -/
theorem complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (r : MemoryInterval) (member : r ∈ t.memory.intervals (2^48)) :
    (circuit (p := p) s n).Spec (populate s t slots r) := by
  refine ⟨batch_complete s t opened r member _ (schedule_bound s t opened), (schedule_spec ..).mpr ⟨?_,?_⟩⟩
  · intro i
    simp only [populate,Vector.getElem_map,populateExclusion,populateCut,schedule_source]
  · intro k
    let a := base slots[k.val]
    have same : atWindow (R := ZMod p) s k (populate s t slots r) = (pointWord a,populateWindow a) := by
      apply Prod.ext
      · simp only [atWindow,populate,Vector.getElem_map,encoded_base,a]
      · apply Vector.ext
        intro j hj
        simp only [atWindow,populate,Vector.getElem_ofFn,Vector.getElem_map,populateExclusion,populateCut,
          schedule_word,populateWindow,a]
    rw [same]
    exact window_complete a (base_room opened k)


/-- At an honest opening, a physical row has an arithmetic certificate exactly when the
original target snapshot publishes it. -/
theorem language_iff (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (row : MemoryIntervalRow (ZMod p)) :
    (∃ x : Input s n (ZMod p), x.1.1 = slots.map encodeSlot ∧ x.1.2.row = row ∧ (circuit s n).Spec x) ↔
      (t.memory.fixedTable (2^48)).Spec row := by
  constructor
  · rintro ⟨x,fields,rfl,ok⟩
    have member := sound s ok
    rw [fields] at member
    let m := s.applyPatch ((slots.map (encodeSlot (p := p))).toList.filterMap decodeSlot)
    have same : m.Equivalent t := MemorySnapshot.equivalent_of_reads fun q h => by
      rw [← read_decodes (p := p) s _ q h, read_encoded s t opened q h, Soundness.Target.toBitVec64_bitVecToWord]
    rw [ByteMemory.fixedTable_spec] at member ⊢
    exact (ByteMemory.intervals_congr ((ByteMemory.agreesBelow_iff ..).mpr same.2)) ▸ member
  · intro member
    obtain ⟨r,hr,rfl⟩ := (ByteMemory.fixedTable_spec ..).mp member
    exact ⟨populate s t slots r,rfl,rfl,complete s t opened r hr⟩

end SP1Clean.Export.PrivateRamInterval
