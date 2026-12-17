module

public import ToClean.Air.ReaderCounts
public import SP1ToMathlib.ListFirstIndex

/-! # Attributing a batch of reads to eligible physical source rows

Clean's multiplicity counts consume physical indices. A reusable index of the complete
eligible payloads selects the first matching row and preserves all query occurrences,
including repeated reads. The assignment theorem exposes those indices and their source
rows in query order.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.ReaderCounts
variable {α : Type} [BEq α] [Hashable α] {n : Nat}

/-- Index the original eligible row positions by complete payload. -/
def sourceIndex (eligible : Fin n → Bool) (payload : Fin n → α) : Std.HashMap α (Fin n) :=
  ((List.finRange n).filter eligible).firstIndex payload

/-- Every covered query selects a real eligible physical source, in the same order
and with the same number of repetitions as the input. -/
theorem sourceIndex_assign [LawfulBEq α] (eligible : Fin n → Bool) (payload : Fin n → α) (requests : List α)
    (covered : ∀ x ∈ requests, ∃ i, eligible i = true ∧ payload i = x) :
    let index := sourceIndex eligible payload
    ∃ rows, requests.mapM (fun x => index[x]?) = some rows ∧ rows.map payload = requests ∧ ∀ i ∈ rows, eligible i = true := by
  let available := (List.finRange n).filter eligible
  let index := sourceIndex eligible payload
  have select (x : α) (present : ∃ i, eligible i = true ∧ payload i = x) :
      ∃ i, index[x]? = some i ∧ payload i = x ∧ eligible i = true := by
    obtain ⟨i,on,key⟩ := present
    have found : (available.find? (fun j => payload j == x)).isSome := by
      exact List.find?_isSome.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,on⟩,by simp [key]⟩
    obtain ⟨j,hit⟩ := Option.isSome_iff_exists.mp found
    refine ⟨j,(List.getElem?_firstIndex available payload x).trans hit,eq_of_beq (List.find?_some (p := fun k => payload k == x) hit),?_⟩
    exact (List.mem_filter.mp (List.mem_of_find?_eq_some hit)).2
  change ∃ rows, requests.mapM (fun x => index[x]?) = some rows ∧ _
  induction requests with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨i,hit,same,on⟩ := select x (covered x List.mem_cons_self)
    obtain ⟨rest,made,order,valid⟩ := ih (fun y m => covered y (List.mem_cons_of_mem _ m))
    exact ⟨i::rest,by simp [List.mapM_cons,hit,made],by simp [same,order],List.forall_mem_cons.mpr ⟨on,valid⟩⟩

end Clean.Air.Flat.ReaderCounts
