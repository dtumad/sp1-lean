module

public import SP1Clean.Export.BootRamIntervals
public import SP1Clean.Semantics.Memory.MemoryPatch

/-! # Byte differences of sparse word edits

A word edit contributes a signed difference at each of its eight byte
addresses. Distinct aligned locations have disjoint RAM footprints. Registers
and unused slots contribute zero, even at RAM address zero.
-/

@[expose] public section

namespace SP1Clean.Export.BootRamEdges
open Semantics Soundness.Target

variable {p : Nat} [Fact p.Prime]

variable {n : Nat}

/-- One unit interval per lane. A negative difference is a field value. -/
def lanes {R : Type} (points : Fin (n+1) → Word R) (change : Fin n → R) :
    List (MemoryIntervalRow R) :=
  List.ofFn fun i : Fin n => ⟨points i.castSucc, points i.succ, change i⟩

private theorem sum_lane {R : Type} [AddCommMonoid R] (a q : Nat) (change : Fin n → R) :
    (List.ofFn (fun i : Fin n => if q = a + i.val then change i else 0)).sum =
      if h : a ≤ q ∧ q < a+n then change ⟨q-a, by omega⟩ else 0 := by
  rw [List.sum_ofFn]
  by_cases h : a ≤ q ∧ q < a + n
  · rw [dite_eq_left h]
    let j : Fin n := ⟨q-a, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (f := fun i : Fin n =>
      if q = a + i.val then change i else 0)]
    · rw [ite_eq_left (show q = a + j.val by dsimp [j]; omega)]
    · intro i _ different
      rw [ite_eq_right (show q ≠ a + i.val by
        intro eq
        exact different (Fin.ext (by dsimp [j]; omega)))]
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (show q ≠ a + i.val by omega)]

private theorem sum_indexed {X R : Type} [AddCommMonoid R] (a q : Nat) (change : Fin n → R)
    (term : X → R) (rows : Fin n → X)
    (each : ∀ i, term (rows i) = if q = a + i.val then change i else 0) :
    ((List.ofFn rows).map term).sum =
      if h : a ≤ q ∧ q < a+n then change ⟨q-a, by omega⟩ else 0 := by
  rw [List.map_ofFn]
  refine Eq.trans ?_ (sum_lane a q change)
  exact congrArg List.sum (congrArg List.ofFn (funext each))

private theorem lane_term (a q i : Nat) (x y : Word (ZMod p)) (v : ZMod p)
    (left : Word.toNat x = a + i) (right : Word.toNat y = a + (i+1)) :
    atByte q (MemoryIntervalRow.mk x y v) = if q = a + i then v else 0 := by
  change (if x.toNat ≤ q ∧ q < y.toNat then v else 0) = _
  rw [left, right]
  exact if_congr (by omega) rfl rfl

/-- No other word contributes to a read inside this block. -/
theorem total_lanes (a : Nat) (points : Fin (n+1) → Word (ZMod p)) (change : Fin n → ZMod p)
    (consecutive : ∀ i : Fin (n+1), Word.toNat (points i) = a + i.val) (q : Nat) :
    total (lanes points change) q =
      if h : a ≤ q ∧ q < a+n then change ⟨q-a, by omega⟩ else 0 := by
  exact sum_indexed a q change (atByte q)
    (fun i => ⟨points i.castSucc, points i.succ, change i⟩)
    (fun i => lane_term a q i.val (points i.castSucc) (points i.succ) (change i)
      (consecutive i.castSucc) (consecutive i.succ))

/-- The change in byte mass due to a single edit relative to the public source. -/
def contribution (s : MemorySnapshot) (q : Nat) (e : MemLoc × BitVec 64) : ZMod p :=
  match e.1 with
  | .reg _ => 0
  | .ram c =>
    if c.toNat * 8 ≤ q ∧ q < c.toNat * 8 + 8
    then ((e.2.extractLsb' (8 * (q - c.toNat * 8)) 8).toNat : ZMod p) - (s.memory.read q).toNat
    else 0

private theorem others (s : MemorySnapshot) (es : List (MemLoc × BitVec 64)) (c : RamCell)
    (fresh : MemLoc.ram c ∉ es.map Prod.fst) (q : Nat)
    (inside : c.toNat * 8 ≤ q ∧ q < c.toNat * 8 + 8) :
    (es.map (contribution (p := p) s q)).sum = 0 := by
  apply List.sum_eq_zero
  intro value mem
  obtain ⟨⟨loc, v⟩, entry, rfl⟩ := List.mem_map.mp mem
  cases loc with
  | reg _ => rfl
  | ram d =>
    have ne : c.toNat ≠ d.toNat := fun eq => fresh (List.mem_map.mpr
      ⟨_, entry, congrArg MemLoc.ram (BitVec.eq_of_toNat_eq eq.symm)⟩)
    simp only [contribution, ite_eq_right (by omega : ¬ (d.toNat * 8 ≤ q ∧ q < d.toNat * 8 + 8))]

/-- The sum of lane effects gives exactly the byte difference of the decoded endpoint. -/
theorem total_patch (s : MemorySnapshot) (es : List (MemLoc × BitVec 64))
    (distinct : (es.map Prod.fst).Nodup) (q : Nat) :
    (es.map (contribution (p := p) s q)).sum =
      ((s.applyPatch es).memory.read q).toNat - ((s.memory.read q).toNat : ZMod p) := by
  induction es with
  | nil => simp [MemorySnapshot.applyPatch]
  | cons e es ih =>
    obtain ⟨loc, v⟩ := e
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons, List.sum_cons]
    cases loc with
    | reg _ => exact (zero_add _).trans (ih tail)
    | ram c =>
      let a := c.toNat * 8
      let bytes := (MemorySnapshot.wordBytes v).toList
      change contribution (p := p) s q (.ram c, v) + _ =
        ((((s.applyPatch es).memory.writeBytes a bytes).read q).toNat : ZMod p) - _
      by_cases h : a ≤ q ∧ q < a + 8
      · have found := ByteMemory.read_writeBytes_inside (s.applyPatch es).memory a bytes (q-a)
          (by simp only [bytes, Vector.length_toList]; omega)
        rw [Nat.add_sub_of_le h.1] at found
        rw [others s es c fresh q h, add_zero, found]
        simp only [contribution, bytes, MemorySnapshot.wordBytes, Vector.getElem_toList, Vector.getElem_ofFn]
        rw [ite_eq_left h]
      · simp only [contribution]
        rw [ite_eq_right h, zero_add, ih tail,
          ByteMemory.read_writeBytes_of_outside _ _ _ _ (by simp only [bytes, Vector.length_toList]; omega)]

/-- Every edit in the supported window has zero contribution outside it. -/
theorem outside_patch (s : MemorySnapshot) (es : List (MemLoc × BitVec 64))
    (within : ∀ e ∈ es, e.1.busAddress < 2^48) (q : Nat) (large : 2^48 ≤ q) :
    (es.map (contribution (p := p) s q)).sum = 0 := by
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨⟨key, value⟩, mem, rfl⟩ := List.mem_map.mp hv
  have bound := within _ mem
  cases key with
  | reg _ => rfl
  | ram c =>
    change c.toNat * 8 < 2^48 at bound
    simp only [contribution, ite_eq_right (by omega : ¬ (c.toNat * 8 ≤ q ∧ q < c.toNat * 8 + 8))]

end SP1Clean.Export.BootRamEdges
