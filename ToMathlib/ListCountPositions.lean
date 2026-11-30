module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.FinRange

/-! # Counting selected prefixes along strict index embeddings

An occurrence-preserving embedding transports prefix counts when all selected entries of the
larger list are in its image. Equal list values at different indices stay distinct.
-/

@[expose] public section
namespace List

private theorem countP_card_positions {α : Type*} (xs : List α) (p : α → Bool) :
    xs.countP p = (Finset.univ.filter (fun i : Fin xs.length => p (xs.get i) = true)).card := by
  rw [← List.toFinset_finRange,(List.nodup_finRange _).card_eq_countP]
  simpa only [List.countP_map,Function.comp_def,Bool.decide_eq_true] using congrArg (List.countP p) (List.map_get_finRange xs).symm

/-- An injective embedding that covers the selected indices preserves the total selected count. -/
theorem countP_of_positions {α β : Type*} (xs : List α) (ys : List β) (p : α → Bool) (q : β → Bool)
    (f : Fin xs.length → Fin ys.length) (inj : Function.Injective f)
    (agrees : ∀ i, p (xs.get i) = q (ys.get (f i))) (covers : ∀ j, q (ys.get j) = true → ∃ i, f i = j) :
    xs.countP p = ys.countP q := by
  rw [countP_card_positions,countP_card_positions]
  apply Finset.card_bij (fun i _ => f i)
  · intro i hi
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,← agrees] using hi
  · exact fun _ _ _ _ same => inj same
  · intro j hj
    have selected := (Finset.mem_filter.mp hj).2
    obtain ⟨i,rfl⟩ := covers j selected
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(agrees i).trans selected⟩,rfl⟩

/-- Count the selected occurrences before any corresponding position of a strictly
increasing embedding. Unselected occurrences of the larger list may lie anywhere. -/
theorem countP_take_of_positions {α β : Type*} (xs : List α) (ys : List β) (p : α → Bool) (q : β → Bool)
    (f : Fin xs.length → Fin ys.length) (inc : StrictMono f) (agrees : ∀ i, p (xs.get i) = q (ys.get (f i)))
    (covers : ∀ j, q (ys.get j) = true → ∃ i, f i = j) (k : Fin xs.length) :
    (xs.take k.val).countP p = (ys.take (f k).val).countP q := by
  have left : (xs.take k.val).length = k.val := List.length_take_of_le k.isLt.le
  have right : (ys.take (f k).val).length = (f k).val := List.length_take_of_le (f k).isLt.le
  let src (i : Fin (xs.take k.val).length) : Fin xs.length := ⟨i.val,Nat.lt_trans (show i.val < k.val by simpa only [left] using i.isLt) k.isLt⟩
  let dst (j : Fin (ys.take (f k).val).length) : Fin ys.length := ⟨j.val,Nat.lt_trans (show j.val < (f k).val by simpa only [right] using j.isLt) (f k).isLt⟩
  let restricted (i : Fin (xs.take k.val).length) : Fin (ys.take (f k).val).length :=
    ⟨(f (src i)).val,by rw [right]; apply inc; change i.val < k.val; simpa only [left] using i.isLt⟩
  apply countP_of_positions _ _ p q restricted
  · intro i j same
    have values : (f (src i)).val = (f (src j)).val := congrArg (fun x : Fin (ys.take (f k).val).length => x.val) same
    exact Fin.ext (congrArg (fun x : Fin xs.length => x.val) (inc.injective (Fin.ext values)))
  · intro i
    simpa only [List.get_eq_getElem,List.getElem_take] using agrees (src i)
  · intro j selected
    have inTarget : q (ys.get (dst j)) = true := by
      simpa only [List.get_eq_getElem,List.getElem_take] using selected
    obtain ⟨i,eq⟩ := covers (dst j) inTarget
    have before : f i < f k := by rw [eq]; change j.val < (f k).val; simpa only [right] using j.isLt
    refine ⟨⟨i.val,by rw [left]; exact inc.lt_iff_lt.mp before⟩,Fin.ext (congrArg (fun x : Fin ys.length => x.val) eq)⟩

end List
