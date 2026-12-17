module

public import SP1Clean.Proofs.Completeness.WriteQuietGap
import SP1Clean.Math.WordEquality
import ToClean.Air.PayloadReadCounts

/-! # The physical rank keys funding quiet-opening reads

Both ordered source tables traverse the same cursor, then the terminal closes it. Their
combined active edges are unique even at an empty inventory. The full four-limb edge
identified by the compiler therefore receives its exact multiplicity on one original row.
-/

public section

namespace SP1Clean.WriteProbe.SparseBoundary

open Circuit Air.Flat Semantics Soundness TraceGen

/-- The active edges in physical table order, including the sole terminal. -/
@[expose] def sourceEdges {F : Type} (previous : ℕ) (rows : List (Terminal F)) : List (ℕ × ℕ) :=
  let edge := fun before (r : Terminal F) => (before,r.key + 1)
  orderedInputs false edge previous rows ++
    (orderedInputs true edge previous rows ++ [(lastCursor previous rows, 2^48+1)])

/-- An opening's physical provenance is exactly membership in the active source inventory. -/
theorem mem_sourceEdges {F : Type} (previous : ℕ) (rows : List (Terminal F)) (edge : ℕ × ℕ) :
    edge ∈ sourceEdges previous rows ↔ HasEdge previous rows edge := by
  simp only [sourceEdges,List.mem_append,List.mem_singleton,HasEdge]
  constructor
  · rintro (reg | ram | last)
    · exact .inl ⟨false,reg⟩
    · exact .inl ⟨true,ram⟩
    · exact .inr last
  · rintro (⟨_|_,found⟩ | last)
    · exact .inl found
    · exact .inr (.inl found)
    · exact .inr (.inr last)

private theorem perm_walk {F : Type} (previous : ℕ) (rows : List (Terminal F)) :
    (sourceEdges previous rows).Perm (rowEdges previous rows) := by
  induction rows generalizing previous with
  | nil => exact .refl _
  | cons r rs ih =>
    have tail := ih (r.key+1)
    cases selected : r.ram
    · simpa only [sourceEdges,rowEdges,orderedInputs,lastCursor,selected,↓reduceIte,
        Bool.false_eq_true,List.cons_append] using tail.cons (previous,r.key+1)
    · simp only [sourceEdges,rowEdges,orderedInputs,lastCursor,selected,↓reduceIte,
        Bool.true_eq_false,List.cons_append]
      exact List.perm_middle.trans (tail.cons _)

private theorem ends_walk {F : Type} (previous : ℕ) (rows : List (Terminal F)) :
    (rowEdges previous rows).map Prod.snd = rows.map (fun r => r.key + 1) ++ [2^48+1] := by
  induction rows generalizing previous with
  | nil => rfl
  | cons r rs ih => simp only [rowEdges,List.map_cons,ih,List.cons_append]

private theorem unique_edges {F : Type} (previous : ℕ) (rows : List (Terminal F))
    (ordered : rows.Pairwise (fun a b => a.key < b.key)) (bounded : ∀ r ∈ rows,r.key < 2^48) :
    (sourceEdges previous rows).Nodup := by
  apply (perm_walk previous rows).nodup_iff.mpr
  apply List.Nodup.of_map Prod.snd
  rw [ends_walk]
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr (ordered.imp (fun a => Nat.succ_lt_succ a)),by simp,?_⟩
  intro a ha b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain rfl := List.mem_singleton.mp hb
  exact Nat.succ_lt_succ (bounded r hr)

private theorem edge_bounds {F : Type} (previous : ℕ) (rows : List (Terminal F))
    (start : previous ≤ 2^48) (bounded : ∀ r ∈ rows, r.key < 2^48) :
    ∀ edge ∈ sourceEdges previous rows, edge.1 < 2^64 ∧ edge.2 < 2^64 := by
  intro edge used
  have inside := (perm_walk previous rows).mem_iff.mp used
  clear used
  induction rows generalizing previous with
  | nil =>
    obtain rfl := List.mem_singleton.mp inside
    dsimp only
    omega
  | cons r rs ih =>
    have b := bounded r (.head _)
    rcases List.mem_cons.mp inside with rfl | later
    · dsimp only; omega
    · exact ih (r.key+1) (by omega) (fun s m => bounded s (.tail _ m)) later

variable {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)]

/-- Encoding of both endpoints in the physical four-limb payload. -/
@[expose] def encodeGap (edge : ℕ × ℕ) : Word (ZMod p) × Word (ZMod p) := (cursor edge.1,cursor edge.2)

private theorem decode_cursor {n : ℕ} (h : n < 2^64) : Word.toNat (cursor (p := p) n) = n := by
  rw [cursor, ← Word.toBitVec64_toNat (Semantics.isU64_bitVecToWord _), Semantics.toBitVec64_bitVecToWord,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem decode_edge (rows : List (Terminal (ZMod p))) (bounded : ∀ r ∈ rows,r.key < 2^48)
    (edge : ℕ × ℕ) (inside : edge ∈ sourceEdges 0 rows) :
    ((encodeGap (p := p) edge).1.toNat,(encodeGap (p := p) edge).2.toNat) = edge := by
  obtain ⟨left,right⟩ := edge_bounds 0 rows (by decide) bounded _ inside
  simp only [encodeGap,decode_cursor left,decode_cursor right]

/-- A real, bounded physical opening recovers the exact encoded pair of its owning edge. -/
theorem encoded_edge_mem (rows : List (Terminal (ZMod p))) (bounded : ∀ r ∈ rows,r.key < 2^48)
    (edge : Word (ZMod p) × Word (ZMod p)) (lo : edge.1.isU64) (hi : edge.2.isU64)
    (used : HasEdge 0 rows (edge.1.toNat,edge.2.toNat)) :
    edge ∈ (sourceEdges 0 rows).map encodeGap := by
  have src := (mem_sourceEdges 0 rows _).mpr used
  have dec := decode_edge rows bounded _ src
  refine List.mem_map.mpr ⟨_,src,Prod.ext ?_ ?_⟩
  · exact Word.eq_of_toNat_eq (Semantics.isU64_bitVecToWord _) lo (congrArg Prod.fst dec)
  · exact Word.eq_of_toNat_eq (Semantics.isU64_bitVecToWord _) hi (congrArg Prod.snd dec)

/-- Distinct active physical rows keep distinct eight-limb messages in the field. -/
theorem encoded_edges_unique (rows : List (Terminal (ZMod p)))
    (ordered : rows.Pairwise (fun a b => a.key < b.key)) (bounded : ∀ r ∈ rows,r.key < 2^48) :
    ((sourceEdges 0 rows).map (encodeGap (p := p))).Nodup := by
  apply List.Nodup.of_map (fun edge : Word (ZMod p) × Word (ZMod p) => (edge.1.toNat,edge.2.toNat))
  simp only [List.map_map,Function.comp_def]
  have dec := List.map_congr_left (fun e m => decode_edge rows bounded e m)
  rw [dec, List.map_id']
  exact unique_edges 0 rows ordered bounded

end SP1Clean.WriteProbe.SparseBoundary
