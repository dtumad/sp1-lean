module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadRetirement

/-! # Constructive balance of the two per-retirement grouping ledgers

The continuing rows produce the incoming prefixes of their successors, including
when consecutive receipts have identical amounts. The sole terminating row emits
the exact summary consumed by the retirement.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

/-- The final summary of a group whose first incoming prefix need not be zero. -/
@[expose] def assembled (clock : fields 3 SP1Field) (n spent made : ℕ) (cs : List (Contribution SP1Field)) : Prefix SP1Field :=
  Prefix.encode clock (n+cs.length) (spent+(cs.map (fun c => Address.toNat c.consumed)).sum)
    (made+(cs.map (fun c => Address.toNat c.produced)).sum)

private theorem assembled_cons (clock : fields 3 SP1Field) (n spent made : ℕ) (c : Contribution SP1Field)
    (tail : List (Contribution SP1Field)) :
    assembled clock (n+1) (spent+Address.toNat c.consumed) (made+Address.toNat c.produced) tail =
      assembled clock n spent made (c::tail) := by
  simp only [assembled,List.map_cons,List.sum_cons,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

attribute [local irreducible] Address.toNat Address.ofNat

private def GroupLedgers (clock : fields 3 SP1Field) (n spent made : ℕ) (cs : List (Contribution SP1Field)) : Prop :=
  let rs := compileParts n spent made cs
  Prefix.encode clock n spent made :: (rs.filter (fun r => r.more = 1)).map Part.next = rs.map Part.before ∧
    ((rs.filter (fun r => r.last = 1)).map Part.next) = [assembled clock n spent made cs]

private theorem single_lists {R M : Type*} (r : R) (more last : R → Bool) (before next : R → M)
    {open_ closed : M} (off : ¬more r) (on_ : last r) (first : before r = open_) (final : next r = closed) :
    open_ :: ([r].filter more).map next = [r].map before ∧ ([r].filter last).map next = [closed] := by
  rw [List.filter_cons_of_neg off,List.filter_cons_of_pos on_]
  simp only [List.filter_nil,List.map_nil,List.map_cons,first,final,and_self]

private theorem closed_next (clock : fields 3 SP1Field) (n spent made : ℕ) (c : Contribution SP1Field)
    (first : c.source.clock = clock) :
    (Part.encode c n spent made true).next = assembled clock n spent made [c] := by
  have encodeNext : (Part.encode c n spent made true).next = Prefix.encode c.source.clock (n+1)
      (spent+Address.toNat c.consumed) (made+Address.toNat c.produced) := rfl
  rw [encodeNext,first,← assembled_cons]
  simp only [assembled,List.length_nil,List.map_nil,List.sum_nil,add_zero]

private theorem single (clock : fields 3 SP1Field) (n spent made : ℕ) (c : Contribution SP1Field) (first : c.source.clock = clock) :
    GroupLedgers clock n spent made [c] := by
  let r := Part.encode c n spent made true
  have compiled : compileParts n spent made [c] = [r] := rfl
  unfold GroupLedgers
  rw [compiled]
  apply single_lists r (fun x => decide (x.more = 1)) (fun x => decide (x.last = 1)) Part.before Part.next
  · exact mt of_decide_eq_true (show (0 : SP1Field) ≠ 1 from zero_ne_one)
  · exact decide_eq_true (show (1 : SP1Field) = 1 from rfl)
  · exact congrArg (fun clk => Prefix.encode clk n spent made) first
  · exact closed_next clock n spent made c first

private theorem prepend (clock : fields 3 SP1Field) (n spent made : ℕ) (c d : Contribution SP1Field) (rest : List (Contribution SP1Field))
    (first : c.source.clock = clock)
    (tail : GroupLedgers clock (n+1) (spent+Address.toNat c.consumed) (made+Address.toNat c.produced) (d::rest)) :
    GroupLedgers clock n spent made (c::d::rest) := by
  obtain ⟨prefixes,summary⟩ := tail
  let rs := compileParts (n+1) (spent+Address.toNat c.consumed) (made+Address.toNat c.produced) (d::rest)
  change Prefix.encode clock (n+1) _ _ :: (rs.filter _).map Part.next = rs.map Part.before at prefixes
  change (rs.filter _).map Part.next = [_] at summary
  change _ :: ((Part.encode c n spent made false :: rs).filter _).map _ =
    (Part.encode c n spent made false :: rs).map _ ∧
    ((Part.encode c n spent made false :: rs).filter _).map _ = [_]
  have thisAfter : (Part.encode c n spent made false).next = Prefix.encode clock (n+1)
      (spent+Address.toNat c.consumed) (made+Address.toNat c.produced) := by
    simp only [Part.encode,Part.next,Prefix.encode,first]
  have thisBefore : (Part.encode c n spent made false).before = Prefix.encode clock n spent made := by
    simp only [Part.encode,first]
  have more : (Part.encode c n spent made false).more = 1 := rfl
  have last : (Part.encode c n spent made false).last = 0 := rfl
  constructor
  · have chosen : decide ((Part.encode c n spent made false).more = 1) = true := by rw [more]; decide
    rw [List.filter_cons_of_pos (p := fun r : Part SP1Field => decide (r.more = 1)) chosen,List.map_cons,List.map_cons,thisBefore,thisAfter,prefixes]
  · have skipped : decide ((Part.encode c n spent made false).last = 1) = false := by rw [last]; decide
    rw [List.filter_cons_of_neg (p := fun r : Part SP1Field => decide (r.last = 1)) (by rw [skipped]; decide),summary,assembled_cons]

attribute [local irreducible] GroupLedgers

private theorem build_group (clock : fields 3 SP1Field) (n spent made : ℕ) (cs : List (Contribution SP1Field))
    (nonempty : cs ≠ []) (same : ∀ c ∈ cs, c.source.clock = clock) : GroupLedgers clock n spent made cs := by
  induction cs generalizing n spent made with
  | nil => contradiction
  | cons c xs ih =>
    have first := same c (List.mem_cons_self ..)
    cases xs with
    | nil => exact single clock n spent made c first
    | cons d rest =>
      exact prepend clock n spent made c d rest first
        (ih _ _ _ (List.cons_ne_nil d rest) (fun t m => same t (List.mem_cons_of_mem _ m)))

/-- The exact two signed message lists for a nonempty group of original receipts. -/
theorem compileParts_ledgers (clock : fields 3 SP1Field) (n spent made : ℕ) (cs : List (Contribution SP1Field))
    (nonempty : cs ≠ []) (same : ∀ c ∈ cs, c.source.clock = clock) :
    let rs := compileParts n spent made cs
    Prefix.encode clock n spent made :: (rs.filter (fun r => r.more = 1)).map Part.next = rs.map Part.before ∧
      ((rs.filter (fun r => r.last = 1)).map Part.next) = [assembled clock n spent made cs] := by
  simpa only [GroupLedgers] using build_group clock n spent made cs nonempty same

end SP1Clean.BoundaryPayload
