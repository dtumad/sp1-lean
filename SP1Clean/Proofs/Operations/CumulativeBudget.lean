module

public import SP1Clean.Native.Operations.CumulativeBudget

/-! # Complete unordered ledgers for nonwrapping cumulative resource accounting

Each charge funds an existing three-limb addition. Its result is returned to the same
resource's state channel. One terminal row supplies the zero origin and consumes the
claimed total. Summing the full signed ledger authenticates the natural total, including
when rows are reordered or charge zero. The argument applies separately at each resource key.
-/

public section

open Clean

namespace SP1Clean.CumulativeBudget
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Content of the paid unit-interaction ledgers for a single resource at its fixed
terminal row. All charges and all state occurrences retain their multiplicities. -/
@[expose] def Accounts (limit : ℕ) (charges : List ℕ) (rows : List (AddressSum.Inputs (ZMod p))) (terminal : fields 3 (ZMod p)) : Prop :=
  (∀ r ∈ rows, AddressSum.Spec r) ∧
    (rows.map (·.right)).Perm (charges.map (Address.ofNat (p := p))) ∧
    (Address.ofNat 0 :: rows.map (·.result)).Perm (terminal :: rows.map (·.left)) ∧ Spec limit terminal

private theorem paid_total {limit : ℕ} {charges : List ℕ} {rows : List (AddressSum.Inputs (ZMod p))} {terminal : fields 3 (ZMod p)}
    (valid : Accounts limit charges rows terminal) (bounded : ∀ n ∈ charges, n < 2^48) :
    charges.sum = Address.toNat terminal := by
  obtain ⟨adds,paid,closed,_⟩ := valid
  have requests := (paid.map Address.toNat).sum_eq
  simp only [List.map_map,Function.comp_def] at requests
  have decoded : (charges.map fun n => Address.toNat (Address.ofNat (p := p) n)) = charges := by
    conv_rhs => rw [← List.map_id charges]
    exact List.map_congr_left (fun _ m => Address.toNat_ofNat _ (bounded _ m))
  rw [decoded] at requests
  have states := (closed.map Address.toNat).sum_eq
  simp only [List.map_cons,List.map_map,Function.comp_def,List.sum_cons,Address.toNat_ofNat _ (by decide : 0 < 2^48),Nat.zero_add] at states
  have steps : (rows.map fun r => Address.toNat r.result) =
      rows.map fun r => Address.toNat r.left + Address.toNat r.right := List.map_congr_left (fun _ m => (adds _ m).2.2.2)
  rw [steps,List.sum_map_add] at states
  omega

private def populate (start : ℕ) : List ℕ → List (AddressSum.Inputs (ZMod p))
  | [] => []
  | n :: ns => row start n :: populate (start+n) ns

private theorem populate_spec (ns : List ℕ) (start : ℕ) (fits : start+ns.sum < 2^48) :
    (∀ r ∈ populate (p := p) start ns, AddressSum.Spec r) ∧
    ((populate (p := p) start ns).map (·.right)) = ns.map (Address.ofNat (p := p)) ∧
    Address.ofNat start :: (populate (p := p) start ns).map (·.result) =
      (populate (p := p) start ns).map (·.left) ++ [Address.ofNat (start+ns.sum)] := by
  induction ns generalizing start with
  | nil => simp [populate]
  | cons n ns ih =>
    rw [List.sum_cons] at fits
    obtain ⟨adds,charges,states⟩ := ih (start+n) (by omega)
    simp only [populate,List.map_cons,List.sum_cons,List.cons_append]
    refine ⟨?_,congrArg (List.cons _) charges,?_⟩
    · intro r m
      rcases List.mem_cons.mp m with rfl | tail
      · exact AddressSum.spec_ofNat _ _ (by omega)
      · exact adds _ tail
    · simpa only [row,Nat.add_assoc] using congrArg (List.cons (Address.ofNat start)) states

/-- Existence of locally valid charge rows and a balanced terminal is exactly the public
natural inequality on any physically representable inventory, including an empty one. -/
theorem accounts_iff (limit : ℕ) (charges : List ℕ) (fits : charges.sum < 2^48) :
    (∃ rows terminal, Accounts (p := p) limit charges rows terminal) ↔ charges.sum ≤ limit := by
  constructor
  · rintro ⟨rows,terminal,valid⟩
    exact (paid_total valid (fun _ m => (List.le_sum_of_mem m).trans_lt fits)).symm ▸ valid.2.2.2.2
  · intro small
    let rows := populate (p := p) 0 charges
    let terminal := Address.ofNat (p := p) charges.sum
    obtain ⟨checked,paid,closed⟩ := populate_spec (p := p) charges 0 (by simpa)
    refine ⟨rows,terminal,checked,paid ▸ .refl _,?_,(terminal_iff _ _ fits).mpr small⟩
    simp only [Nat.zero_add] at closed
    exact closed ▸ List.perm_append_singleton _ _

end SP1Clean.CumulativeBudget
