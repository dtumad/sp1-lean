module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Operations.BoundaryPayloadClock

/-! # Constructing all rows of one retirement group

Start both work sums and the ordinal at zero, retain every original receipt in
order, and mark the final occurrence. Only the totals of the entire input list
are needed to prove that every intermediate representation fits.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

/-- A canonical partial sum at an arbitrary cut within a single retirement. -/
@[expose] def Prefix.encode (clock : fields 3 SP1Field) (n consumed produced : ℕ) : Prefix SP1Field :=
  ⟨clock,Address.ofNat n,Address.ofNat consumed,Address.ofNat produced⟩

/-- Preserve the original receipt; no separately hinted amount enters either sum. -/
@[expose] def Part.encode (c : Contribution SP1Field) (n consumed produced : ℕ) (last : Bool) : Part SP1Field :=
  ⟨c,Prefix.encode c.source.clock n consumed produced,Address.ofNat (n+1),
    Address.ofNat (consumed+Address.toNat c.consumed),Address.ofNat (produced+Address.toNat c.produced),
    if last then 0 else 1,if last then 1 else 0⟩

/-- All live rows have a single active outgoing role. -/
theorem Part.encode_active (c : Contribution SP1Field) (n spent made : ℕ) (last : Bool) :
    (Part.encode c n spent made last).active = 1 := by cases last <;> simp [Part.active,Part.encode]

/-- Bounded receipts and exact natural totals are sufficient for the native grouping row. -/
theorem Part.encode_valid (c : Contribution SP1Field) (n spent made : ℕ) (last : Bool)
    (old : Address.Bounded c.consumed) (new : Address.Bounded c.produced)
    (count : n+1 < 2^48) (cFits : spent+Address.toNat c.consumed < 2^48)
    (pFits : made+Address.toNat c.produced < 2^48) : (Part.encode c n spent made last).Valid := by
  have first : AddressSum.Spec (p := SP1Prime) ⟨Address.ofNat n,#v[1,0,0],Address.ofNat (n+1)⟩ :=
    AddressSum.spec_ofNat n 1 count
  have second := AddressSum.spec_ofNat (p := SP1Prime) spent _ cFits
  have third := AddressSum.spec_ofNat (p := SP1Prime) made _ pFits
  rw [Address.ofNat_toNat old] at second
  rw [Address.ofNat_toNat new] at third
  refine ⟨?_,?_,Or.inr (Part.encode_active ..),rfl,?_,second,third⟩
  · cases last <;> first | exact Or.inl rfl | exact Or.inr rfl
  · cases last <;> first | exact Or.inl rfl | exact Or.inr rfl
  · change AddressSum.Spec ⟨Address.ofNat n,#v[(Part.encode c n spent made last).active,0,0],Address.ofNat (n+1)⟩
    rwa [Part.encode_active]

/-- Retain every receipt, including repeated values and zero changes, in input order. -/
@[expose] def compileParts (n spent made : ℕ) : List (Contribution SP1Field) → List (Part SP1Field)
  | [] => []
  | c :: rest => Part.encode c n spent made rest.isEmpty ::
      compileParts (n+1) (spent+Address.toNat c.consumed) (made+Address.toNat c.produced) rest

/-- Exact physical inputs, in order and with their original multiplicities. -/
theorem compileParts_receipts (n spent made : ℕ) (cs : List (Contribution SP1Field)) :
    (compileParts n spent made cs).map Part.receipt = cs := by
  induction cs generalizing n spent made with
  | nil => rfl
  | cons c rest ih => simp only [compileParts,List.map_cons,Part.encode,ih]

/-- Physical height is charged to the actual number of transfers and headers in the group. -/
theorem compileParts_length (n spent made : ℕ) (cs : List (Contribution SP1Field)) :
    (compileParts n spent made cs).length = cs.length := by
  simpa only [List.length_map] using congrArg List.length (compileParts_receipts n spent made cs)

/-- Representability of the final counts implies representability at all private stages.
No semantic bound is imposed on the guest during a partially accounted HINT_READ. -/
theorem compileParts_valid (n spent made : ℕ) (cs : List (Contribution SP1Field))
    (words : ∀ c ∈ cs, Address.Bounded c.consumed ∧ Address.Bounded c.produced)
    (count : n+cs.length < 2^48)
    (cFits : spent + (cs.map (fun c => Address.toNat c.consumed)).sum < 2^48)
    (pFits : made + (cs.map (fun c => Address.toNat c.produced)).sum < 2^48) :
    ∀ r ∈ compileParts n spent made cs, r.Valid := by
  induction cs generalizing n spent made with
  | nil => simp [compileParts]
  | cons c rest ih =>
    simp only [List.length_cons] at count
    simp only [List.map_cons,List.sum_cons] at cFits pFits
    intro r member
    rcases List.mem_cons.mp member with rfl | later
    · exact Part.encode_valid c n spent made _ (words c (by simp)).1 (words c (by simp)).2
        (by omega) (by omega) (by omega)
    · exact ih (n+1) (spent+Address.toNat c.consumed) (made+Address.toNat c.produced)
        (fun c mem => words c (List.mem_cons_of_mem _ mem)) (by omega) (by omega) (by omega) r later

end SP1Clean.BoundaryPayload
