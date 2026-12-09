module

public import SP1Clean.Semantics.Host.HintQueue

/-! # Decoding an ordered suffix of the canonical incoming hint store -/

@[expose] public section

namespace SP1Clean.Semantics.HintQueue

/-- In the canonical incoming store the newest node is numbered by the queue length. -/
theorem ofList_head (hints : List Bytes) : (ofList hints).2 = hints.length := by
  cases hints with
  | nil => rfl
  | cons bytes rest =>
    change (ofList rest).1.size + 1 = rest.length + 1
    rw [ofList_size]

/-- Terminal authentication at the suffix length recovers its complete ordered contents. -/
theorem decode_suffix (consumed suffix : List Bytes) :
    decode? (ofList (consumed ++ suffix)).1 suffix.length = some suffix := by
  have extension : Extends (ofList suffix).1 (ofList (consumed ++ suffix)).1 := by
    induction consumed with
    | nil => exact Extends.refl _
    | cons bytes rest ih => exact ih.trans (extends_push _ _)
  have suffixAt := (ofList_represents suffix).extend extension
  rw [ofList_head] at suffixAt
  exact decode?_of_represents suffixAt

/-- FIFO contents of the original store at an incoming pointer, in queue order. -/
def suffixAt (xs : List Bytes) (i : Nat) : List Bytes := (xs.reverse.take i).reverse

/-- Each in-range pointer denotes the corresponding suffix, including the empty root. -/
theorem represents_suffixAt (xs : List Bytes) (i : Nat) (inside : i ≤ xs.length) :
    Represents (ofList xs).1 i (suffixAt xs i) := by
  let consumed := (xs.reverse.drop i).reverse
  have split : consumed ++ suffixAt xs i = xs := by
    rw [show consumed ++ suffixAt xs i = ((xs.reverse.take i) ++ xs.reverse.drop i).reverse from
      (List.reverse_append ..).symm, List.take_append_drop, List.reverse_reverse]
  have len : (suffixAt xs i).length = i := by simp [suffixAt,inside]
  exact (decode?_eq_some_iff ..).mp (by simpa only [split,len] using decode_suffix consumed (suffixAt xs i))

end SP1Clean.Semantics.HintQueue
