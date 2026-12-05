module

public import SP1Clean.Native.Chips.Keccak.Round

/-! # Constructing the local SP1 round columns from the incoming lanes -/

@[expose] public section

namespace SP1Clean.Native.Keccak
open Specs.Keccak256
variable {p : ℕ}

/-- Flatten 25 lanes to their 100 little-endian field limbs in guest order. -/
def limbColumns (state : Lanes) : Vector (F p) 100 := .ofFn fun i =>
  (limbsOfLane (state ⟨i.val / 4 % 5, by omega⟩ ⟨i.val / 20, by omega⟩))[i.val % 4]

/-- Flatten all 1,600 state bits in the permutation row's physical lane order. -/
def bitColumns (state : Lanes) : Vector (F p) 1600 := .ofFn fun i =>
  (bitsOfLane (state ⟨i.val / 64 % 5, by omega⟩ ⟨i.val / 320, by omega⟩))[i.val % 64]

/-- Flatten the 64 parity bits for each of the five θ columns. -/
def parityColumns (column : Fin 5 → BitVec 64) : Vector (F p) 320 := .ofFn fun i =>
  (bitsOfLane (column ⟨i.val / 64, by omega⟩))[i.val % 64]

theorem limbColumns_get (state : Lanes) (y x : Fin 5) (l : Fin 4) :
    (limbColumns state : Vector (F p) 100)[limbIndex y x l] = (limbsOfLane (state x y))[l] := by
  simp only [limbColumns, Fin.getElem_fin, Vector.getElem_ofFn, limbIndex]
  have hx : ((5 * y.val + x.val) * 4 + l.val) / 4 % 5 = x.val := by omega
  have hy : ((5 * y.val + x.val) * 4 + l.val) / 20 = y.val := by omega
  have hk : ((5 * y.val + x.val) * 4 + l.val) % 4 = l.val := by omega
  simp only [hx, hy, hk, Fin.eta]

private theorem bitColumns_get (state : Lanes) (y x : Fin 5) (z : Fin 64) :
    (bitColumns state : Vector (F p) 1600)[bitIndex y x z] = (bitsOfLane (state x y))[z] := by
  simp only [bitColumns, Fin.getElem_fin, Vector.getElem_ofFn, bitIndex]
  have hx : ((5 * y.val + x.val) * 64 + z.val) / 64 % 5 = x.val := by omega
  have hy : ((5 * y.val + x.val) * 64 + z.val) / 320 = y.val := by omega
  have hk : ((5 * y.val + x.val) * 64 + z.val) % 64 = z.val := by omega
  simp only [hx, hy, hk, Fin.eta]

private theorem parityColumns_get (column : Fin 5 → BitVec 64) (x : Fin 5) (z : Fin 64) :
    (parityColumns column : Vector (F p) 320)[columnBitIndex x z] = (bitsOfLane (column x))[z] := by
  simp only [parityColumns, Fin.getElem_fin, Vector.getElem_ofFn, columnBitIndex]
  have hx : (64 * x.val + z.val) / 64 = x.val := by omega
  have hz : (64 * x.val + z.val) % 64 = z.val := by omega
  simp only [hx, hz, Fin.eta]

/-- Plonky3 stores the permutation preimage in otherwise unused SP1 round columns. -/
def populate [Fact p.Prime] (preimage state : Lanes) (r : Fin 24) : Row (F p) :=
  let theta := state.theta
  let chi := theta.rhoPi.chi
  { stepFlags := oneHot r
    exportFlag := 0
    preimage := limbColumns preimage
    a := limbColumns state
    c := parityColumns state.columnParity
    cPrime := parityColumns (Theta.cPrime state)
    aPrime := bitColumns theta
    aPrimePrime := limbColumns chi
    aPrimePrime00Bits := bitsOfLane (chi 0 0)
    aPrimePrimePrime00Limbs := limbsOfLane (chi 0 0 ^^^ roundConstants[r].toBitVec) }

variable [Fact p.Prime]

theorem populate_spec (hp : 2 ^ 16 < p) (preimage state : Lanes) (r : Fin 24) :
    Round.Spec (populate preimage state r : Row (F p)) := by
  let row : Row (F p) := populate preimage state r
  have flags : row.stepFlags = oneHot r := rfl
  have a (y x : Fin 5) : row.aLane y x = limbsOfLane (state x y) := by
    ext l hl
    simp only [Row.aLane, Row.aLimb, row, populate, Vector.getElem_ofFn]
    exact limbColumns_get (p := p) state y x ⟨l, hl⟩
  have c (x : Fin 5) : row.cLane x = bitsOfLane (state.columnParity x) := by
    ext z hz
    simp only [Row.cLane, Row.cBit, row, populate, Vector.getElem_ofFn]
    exact parityColumns_get (p := p) state.columnParity x ⟨z, hz⟩
  have cp (x : Fin 5) : row.cPrimeLane x = bitsOfLane (Theta.cPrime state x) := by
    ext z hz
    simp only [Row.cPrimeLane, Row.cPrimeBit, row, populate, Vector.getElem_ofFn]
    exact parityColumns_get (p := p) (Theta.cPrime state) x ⟨z, hz⟩
  have theta (y x : Fin 5) : row.aPrimeLane y x = bitsOfLane (state.theta x y) := by
    ext z hz
    simp only [Row.aPrimeLane, Row.aPrimeBit, row, populate, Vector.getElem_ofFn]
    exact bitColumns_get (p := p) state.theta y x ⟨z, hz⟩
  have chi (y x : Fin 5) : row.aPrimePrimeLane y x = limbsOfLane (state.theta.rhoPi.chi x y) := by
    ext l hl
    simp only [Row.aPrimePrimeLane, Row.aPrimePrimeLimb, row, populate, Vector.getElem_ofFn]
    exact limbColumns_get (p := p) state.theta.rhoPi.chi y x ⟨l, hl⟩
  have src : lanesOf row.aLane = state := by funext x y; simp only [lanesOf, a, laneOf_limbsOfLane hp]
  change Round.Spec row
  refine ⟨⟨r, flags⟩, ?_, ?_, ?_⟩
  · unfold Theta.Spec
    rw [src]
    exact ⟨a, c, cp, theta⟩
  · intro lanes eq
    have h : lanes = state.theta := by
      funext x y
      have bits := (eq y x).symm.trans (theta y x)
      apply BitVec.eq_of_getLsbD_eq
      intro z hz
      exact ofBool_injective (p := p) (by simpa only [getElem_bitsOfLane _ _ hz] using congrArg (·[z]) bits)
    exact h ▸ chi
  · intro j hj
    have jr : j = r := by
      by_contra ne
      have h := congrArg (fun v : Vector (F p) 24 => v[j.val]) (flags.symm.trans hj)
      simp [oneHot, ne] at h
    subst j
    exact ⟨_, rfl, chi 0 0, rfl⟩

end SP1Clean.Native.Keccak
