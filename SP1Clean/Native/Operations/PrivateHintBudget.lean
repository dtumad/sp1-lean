module

public import SP1Clean.Native.Operations.PrivateHintSuffix
public import SP1Clean.Native.Operations.AddressOrder
public import ToClean.Air.PrefixEndLookup

/-! # The combined node and byte budget of the private FIFO

Each occupied buffer uses one unit before its bytes are counted. The final byte total
comes from the existing scan. Selecting the remaining allowance from the node mask keeps
the comparison exact even if the public allocation exceeds the field characteristic.
-/

public section

open Clean

namespace SP1Clean.HostHintQueue.PrivateSource.Budget
open Circuit Gadgets Semantics
variable {n b : Nat}

/-- Remaining bytes when each occupied node consumes one unit of the same budget. -/
def allowance {R : Type} (select : (Nat → SP1Field) → Vector R n → R)
    (limit : Fin (2^48)) (s : Suffix.State n b R) : Vector R 3 :=
  Vector.ofFn fun j => select (fun k => (Address.ofNat (p := SP1Prime) (limit.val-k))[j]) s.1.1

private theorem eval_allowance (env : Environment SP1Field) (limit : Fin (2^48)) (s : Var (Suffix.State n b) SP1Field) :
    eval env (allowance PrefixMask.selectExpr limit s) = allowance PrefixMask.select limit (eval env s) := by
  ext j hj
  simp only [allowance,Vector.getElem_ofFn,PrefixMask.eval_selectExpr,circuit_norm]

private theorem allowance_eq {s : Suffix.State n b SP1Field} (valid : Valid s.1) (limit : Fin (2^48)) :
    allowance PrefixMask.select limit s = Address.ofNat (limit.val - (hints s.1).length) := by
  ext j hj
  simp only [allowance,Vector.getElem_ofFn]
  exact PrefixMask.select_eq (fun k => (Address.ofNat (p := SP1Prime) (limit.val-k))[j]) _ (flags valid).1 (flags valid).2

private def countAtMost (n b k : Nat) : FormalAssertion SP1Field (Suffix.State n b) where
  main s := assertZero (PrefixMask.flagAt s.1.1 k)
  Spec s := PrefixMask.flagAt s.1.1 k = 0
  soundness := by circuit_proof_start; subst input; simpa only [PrefixMask.eval_flagAt,circuit_norm] using h_holds
  completeness := by circuit_proof_start; subst input; simpa only [PrefixMask.eval_flagAt,circuit_norm] using h_spec

private def bounds {R : Type} [Zero R] (select : (Nat → SP1Field) → Vector R n → R)
    (limit : Fin (2^48)) (s : Suffix.State n b R) : AddressOrder.Inputs R :=
  ⟨Suffix.atRoot s.2 (Fin.last n),allowance select limit s⟩

/-- Compare the final checked byte total against the allowance at the actual private node count. -/
def circuit (n b : Nat) (limit : Fin (2^48)) : FormalAssertion SP1Field (Suffix.State n b) :=
  (countAtMost n b limit.val).conjunction (AddressOrder.circuit.contramap
    (bounds PrefixMask.selectExpr limit) (bounds PrefixMask.select limit) (fun env s => by
      rw [ProvableStruct.Clean.eval_eq_eval]
      simp only [bounds,circuit_norm,AddressOrder.Inputs.mk.injEq]
      exact ⟨Suffix.eval_atRoot env s.2 _,by simpa only [circuit_norm] using eval_allowance env limit s⟩))

/-- The original queue scan discharges the address comparator's limb bounds. -/
theorem circuit_assumptions (s : Suffix.State n b SP1Field) (limit : Fin (2^48)) (ok : (Suffix.scan n b).Spec s) :
    (circuit n b limit).Assumptions s := by
  refine ⟨trivial,(Suffix.scan_total s ok).1,?_⟩
  change Address.Bounded (allowance PrefixMask.select limit s)
  rw [allowance_eq ((Suffix.scan_spec s).mp ok).1]
  exact Address.bounded_ofNat _

/-- The finite decision checks the count mask and compares two three-limb byte counts. -/
theorem circuit_checks (s : Suffix.State n b SP1Field) (limit : Fin (2^48)) :
    (circuit n b limit).Spec s ↔ PrefixMask.flagAt s.1.1 limit.val = 0 ∧
      Address.toNat (Suffix.atRoot s.2 (Fin.last n)) ≤ Address.toNat (allowance PrefixMask.select limit s) := by
  rfl

/-- The test charges exactly one unit per FIFO node and one per byte, at any allocation. -/
theorem circuit_spec (s : Suffix.State n b SP1Field) (limit : Fin (2^48)) (ok : (Suffix.scan n b).Spec s) :
    (circuit n b limit).Spec s ↔ (hints s.1).length + ((hints s.1).map List.length).sum ≤ limit.val := by
  have valid := ((Suffix.scan_spec s).mp ok).1
  rw [circuit_checks, PrefixMask.flagAt_eq _ (flags valid).1 (flags valid).2, allowance_eq valid,
    Address.toNat_ofNat _ ((Nat.sub_le ..).trans_lt limit.isLt), (Suffix.scan_total s ok).2]
  split <;> simp <;> omega

/-- Evaluate the selected mask bit and the same limb comparison used by the verifier. -/
instance circuitDecidable (s : Suffix.State n b SP1Field) (limit : Fin (2^48)) : Decidable ((circuit n b limit).Spec s) :=
  decidable_of_iff _ (circuit_checks s limit).symm

end SP1Clean.HostHintQueue.PrivateSource.Budget
