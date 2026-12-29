/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.ChannelSource

/-! # Separating one channel from a common signed source

An application may use a different checker for a single large ledger. Channel
descriptors can contain predicates, so equality of descriptors need not be
decidable. Select a unique occurrence by a public test and prove that checking
it separately preserves the complete relation. All readings still use one
original assignment.
-/

@[expose] public section

namespace Clean.Air.Flat.ChannelSource
open LogUpCircuit

/-- One distinguished index and a complete list for the remaining checks.
Neither the source nor the projection depends on an assignment. -/
structure Split (I : Type*) where
  /-- The channel routed to a separate check. -/
  index : I
  /-- The channels still checked by the original scan, in enumeration order. -/
  rest : List I
  covers : ∀ i, i = index ∨ i ∈ rest
  separate : index ∉ rest

namespace Split

variable {I M : Type*} {F : Type} {d : Nat}

/-- Fail when the requested channel is absent or ambiguous. In particular
two descriptors with the same public name cannot silently lose a balance. -/
def select? (ids : {xs : List I // ∀ i, i ∈ xs}) (test : I → Bool) :
    Option {s : Split I // test s.index = true ∧ ∀ j ∈ s.rest, test j = false} :=
  match h : ids.val.filter test with
  | [i] =>
    have hit : test i = true := (List.mem_filter.mp (h ▸ List.mem_singleton_self i)).2
    let rest := ids.val.filter (fun j => !test j)
    have miss (j : I) (hj : j ∈ rest) : test j = false := by
      simpa using (List.mem_filter.mp hj).2
    some ⟨⟨i, rest, by
      intro j
      by_cases keep : test j = true
      · left
        exact List.mem_singleton.mp (h ▸ List.mem_filter.mpr ⟨ids.property j, keep⟩)
      · right
        exact List.mem_filter.mpr ⟨ids.property j, by simp [keep]⟩,
      fun hj => Bool.noConfusion (hit.symm.trans (miss i hj))⟩, hit, miss⟩
  | _ => none

/-- A public split with a known tuple width and enough space for every
position of the distinguished ledger, including vacant sites. -/
structure Bounded (test : I → Bool) (arity capacity : I → Nat) (w space : Nat) where
  /-- Underlying partition of the public channel registry. -/
  split : Split I
  selected : test split.index = true
  unique : ∀ j ∈ split.rest, test j = false
  width : arity split.index = w
  room : capacity split.index ≤ space

/-- Select a unique channel and check its tuple width and physical capacity. -/
def bounded? (ids : {xs : List I // ∀ i, i ∈ xs}) (test : I → Bool)
    (arity capacity : I → Nat) (w space : Nat) : Option (Bounded test arity capacity w space) := do
  let s ← select? ids test
  if h : arity s.val.index = w ∧ capacity s.val.index ≤ space then
    return ⟨s.val, s.property.1, s.property.2, h.1, h.2⟩
  else none

variable (s : Split I)

/-- The indices that remain in the direct scan. -/
abbrev Other := {i // i ∈ s.rest}

/-- Traverse the remaining indices without reordering or deduplicating them. -/
def enumerate : {xs : List s.Other // ∀ i, i ∈ xs} := ⟨s.rest.attach, List.mem_attach _⟩

/-- Restrict the original source to the direct scan, preserving the opening. -/
def remaining (src : ChannelSource F I M d) : ChannelSource F s.Other M d :=
  src.reindex Subtype.val

theorem valid_iff [FiniteField F] (src : ChannelSource F I M d) (localOK : M → Prop) (m : M) :
    src.Valid localOK m ↔ (s.remaining src).Valid localOK m ∧ Balanced (src.read s.index m) := by
  constructor
  · exact fun good => ⟨⟨good.1, fun j => good.2 j.val⟩, good.2 s.index⟩
  · rintro ⟨⟨test, rest⟩, selected⟩
    refine ⟨test, fun i => ?_⟩
    rcases s.covers i with rfl | member
    · exact selected
    · exact rest ⟨i, member⟩

/-- This public degree bound omits the channel using the separate checker. -/
def degreeBound (src : ChannelSource F I M d) :=
  (0 :: s.rest.map (fun i => src.capacity i - 1)).max (by simp)

theorem degree_le (src : ChannelSource F I M d) (j : s.Other) :
    (s.remaining src).capacity j - 1 ≤ s.degreeBound src :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 (List.mem_map_of_mem (f := fun i => src.capacity i - 1) j.property))

end Split

end Clean.Air.Flat.ChannelSource
