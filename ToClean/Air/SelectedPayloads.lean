/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.PackedRows

/-! # Balance of selected payloads

Clean's gated channels account for every physical occurrence. When an
independent check determines order, the channel only needs to establish
a permutation of the selected payloads, including any repetitions.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.PackedRows

variable {F : Type} [FiniteField F] {Msg : TypeMap} [ProvableType Msg]
  (ch : Channel F Msg) (xs ys : List (F × Msg F))

/-- Keep one gated interaction per position on both sides. -/
def messages : List (Interaction F) :=
  xs.map (fun x => ch.pushedIfValue x.1 x.2) ++ ys.map (fun y => ch.pulledIfValue y.1 y.2)

theorem messages_length : (messages ch xs ys).length = xs.length + ys.length := by
  simp only [messages, List.length_append, List.length_map]

/-- Below the physical count bound, Boolean gates recover the exact
multiplicity of every selected payload. -/
theorem messages_iff (left : Binary xs) (right : Binary ys)
    (small : xs.length + ys.length < ringChar F) :
    LogUpBalanced (messages ch xs ys) ↔ (selected xs).Perm (selected ys) := by
  constructor
  · intro paid
    have fit : (messages ch xs ys).length < ringChar F := by rwa [messages_length]
    exact ch.gated_perm_of_balanced xs Prod.fst Prod.snd ys Prod.fst Prod.snd left right
      ⟨LogUpBalanced.exists_push_of_pull fit paid,
       LogUpBalanced.activeCount_push_eq_activeCount_pull_of_isBool fit paid⟩
  · exact ch.gated_logUp_of_perm xs Prod.fst Prod.snd ys Prod.fst Prod.snd left right

end Clean.Air.Flat.PackedRows
