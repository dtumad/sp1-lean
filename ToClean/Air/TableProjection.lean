module

public import ToClean.Air.TableSlots

/-! # Read typed circuit inputs from physical table slots

A verifier can wire several assertions to the same row cells. A bounded slice reads
the same coordinates from symbolic or concrete rows. A slot projection also sees the
occupancy bit, so a channel client can disable the weight of every vacant row.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.TableSlots
open Circuit

variable {F : Type} [FiniteField F] {width capacity : Nat}

/-- Read the coordinates of a provable type from within one physical row. -/
def readAt {R : Type} (M : TypeMap) [ProvableType M] (offset : Nat) (fits : offset + size M ≤ width)
    (row : Vector R width) : M R :=
  fromElements (Vector.ofFn fun i => row[offset + i.val]'(by omega))

theorem eval_readAt (M : TypeMap) [ProvableType M] (offset : Nat) (fits : offset + size M ≤ width)
    (env : Environment F) (row : Var (fields width) F) :
    eval env (readAt M offset fits row) = readAt M offset fits (eval env row) := by
  simp only [readAt, ProvableType.Clean.eval_fromElements, Vector.map_ofFn]
  congr 1
  apply Vector.ext
  intro i hi
  simp [circuit_norm]

theorem readAt_rowPrefix (M : TypeMap) [ProvableType M] (offset : Nat) (fits : offset + size M ≤ width)
    (cells : Array F) : readAt M offset fits (rowPrefix width cells) =
      valueFromOffset M offset (.fromArray cells (.empty F)) := by
  unfold readAt valueFromOffset
  congr 1
  ext i hi
  simp [rowPrefix, Vector.getElem_mapRange, circuit_norm]

theorem readAt_replicate {R : Type} (M : TypeMap) [ProvableType M] (offset : Nat) (fits : offset + size M ≤ width)
    (a : R) : readAt M offset fits (Vector.replicate width a) = fromElements (Vector.replicate _ a) := by
  unfold readAt
  congr 1
  ext
  simp

/-- Apply a row decoder at every physical position with its own occupancy bit. -/
def project {R α : Type} (f : R → Vector R width → α) (x : Input width capacity R) : Vector α capacity :=
  Vector.ofFn fun i => f x.1[i] x.2[i]

theorem eval_project {M : TypeMap} [ProvableType M]
    (vars : Expression F → Var (fields width) F → Var M F) (value : F → Vector F width → M F)
    (commutes : ∀ (env : Environment F) a r, eval env (vars a r) = value (env a) (eval env r))
    (env : Environment F) (x : Var (Input width capacity) F) :
    eval env (project vars x : Var (ProvableVector M capacity) F) = project value (eval env x) := by
  apply Vector.ext
  intro i hi
  rw [← getElem_eval_vector]
  simp only [project, Vector.getElem_ofFn, commutes, circuit_norm]

/-- A projection of packed native rows preserves their order and supplies the same
zero-filled vacant row at every remaining position. -/
theorem project_packCells {α : Type} (f : F → Vector F width → α) (cells : List (Array F)) (room : cells.length ≤ capacity) :
    (project f (packCells width capacity cells)).toList =
      cells.map (fun row => f 1 (rowPrefix width row)) ++
        List.replicate (capacity - cells.length) (f 0 (Vector.replicate width 0)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi _
    by_cases used : i < cells.length <;> simp [project, packCells, pack, List.getElem_append, used]

end Clean.Air.Flat.TableSlots
