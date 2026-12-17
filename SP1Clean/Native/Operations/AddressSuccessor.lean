module

public import SP1Clean.FormalModel.Contracts.AddressSuccessor
public import Clean.Gadgets.IsZeroField
import ToClean.Circuit.EmptyChannelInterface
import ToClean.Circuit.SubcircuitProjection
public import Clean.Air.Circuit

/-! # A local successor for three bounded address limbs

Two Clean zero tests determine when the low limb and both lower limbs are maximal.
The linear result expressions advance the address using four generated witness cells.
No table or interaction is required.
-/

public section

open Clean

namespace SP1Clean.AddressSuccessor
open Circuit
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Propagate the two carries into the three output expressions. -/
@[expose] def advance {R : Type} [Add R] [Sub R] [Mul R] [One R] [OfNat R 65536]
    (a : fields 3 R) (low both : R) : fields 3 R :=
  #v[a[0]+1-65536*low,a[1]+low-65536*both,a[2]+both]

/-- Compare the low digit and then the sum of both lower digits with their maxima. -/
@[expose] def main (a : Var (fields 3) (ZMod p)) : Circuit (ZMod p) (Var (fields 3) (ZMod p)) := do
  let low ← Gadgets.IsZeroField.circuit (a[0]-65535)
  let both ← Gadgets.IsZeroField.circuit (a[0]+a[1]-131070)
  return advance a low both

instance elaborated : ElaboratedCircuit (ZMod p) (fields 3) (fields 3) main := by elaborate_circuit

omit [Fact (2^17 < p)] in
private theorem nat_eq (x : ZMod p) (n : ℕ) (hn : n < p) : x = (n : ZMod p) ↔ x.val = n := by
  have v := ZMod.val_natCast_of_lt hn
  exact ⟨fun h => (congrArg ZMod.val h).trans v,fun h => ZMod.val_injective p (h.trans v.symm)⟩

private theorem of_digits (a b : fields 3 (ZMod p)) (low both : ℕ)
    (b0 : b[0].val < 65536) (b1 : b[1].val < 65536)
    (x : b[0].val+65536*low = a[0].val+1) (y : b[1].val+65536*both = a[1].val+low)
    (z : b[2].val = a[2].val+both) : Spec a b := by
  have total : Address.toNat b = Address.toNat a + 1 := by unfold Address.toNat; omega
  refine ⟨total,⟨fun h => total ▸ Address.toNat_lt h,?_⟩,?_⟩
  · intro fits i
    have top : b[2].val < 65536 := by unfold Address.toNat at total fits; omega
    fin_cases i <;> assumption
  · intro last
    have t := total.trans (congrArg (·+1) last)
    unfold Address.toNat at t
    have zero : b[0].val = 0 := by omega
    have mid : b[1].val = 0 := by omega
    have top : b[2].val = 65536 := by omega
    have hp : 2^17 < p := Fact.out
    ext i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact (ZMod.val_eq_zero _).mp zero
    · exact (ZMod.val_eq_zero _).mp mid
    · exact (nat_eq _ 65536 (by omega)).mpr top

private theorem of_tests (a : fields 3 (ZMod p)) (low both : ZMod p) (ba : Address.Bounded a)
    (first : low = if a[0]-65535 = 0 then 1 else 0)
    (two : both = if a[0]+a[1]-131070 = 0 then 1 else 0) : Spec a (advance a low both) := by
  have hp : 2^17 < p := Fact.out
  have d0 : a[0].val < 65536 := ba 0
  have d1 : a[1].val < 65536 := ba 1
  have d2 : a[2].val < 65536 := ba 2
  have lo : a[0]-65535 = 0 ↔ a[0].val = 65535 := sub_eq_zero.trans (nat_eq _ 65535 (by omega))
  have mid : a[0]+a[1]-131070 = 0 ↔ a[0].val = 65535 ∧ a[1].val = 65535 := by
    rw [sub_eq_zero]
    refine (nat_eq (a[0]+a[1]) 131070 (by omega)).trans ?_
    rw [ZMod.val_add_of_lt (by omega)]
    omega
  have val1 (n : ZMod p) (h : n.val < 65536) : (n+1).val = n.val+1 := by
    have one : (1 : ZMod p).val = 1 := ZMod.val_one p
    rw [ZMod.val_add_of_lt (by rw [one]; omega),one]
  by_cases l : a[0].val = 65535
  · have e0 := (nat_eq _ 65535 (by omega)).mpr l
    by_cases m : a[1].val = 65535
    · have e1 := (nat_eq _ 65535 (by omega)).mpr m
      simp only [lo,mid,l,m,ite_true,and_self] at first two
      subst low both
      apply of_digits a _ 1 1
      all_goals simp [advance,e0,e1,val1 _ d2]
      all_goals norm_num
    · simp only [lo,mid,l,m,ite_true,ite_false,and_false] at first two
      subst low both
      apply of_digits a _ 1 0
      all_goals simp [advance,e0,val1 _ d1]
      all_goals norm_num
      all_goals omega
  · simp only [lo,mid,l,ite_false,false_and] at first two
    subst low both
    apply of_digits a _ 0 0
    all_goals simp [advance,val1 _ d0]
    all_goals omega

/-- Given three bounded input limbs, the circuit returns their exact natural successor. -/
@[expose] def circuit : FormalCircuit (ZMod p) (fields 3) (fields 3) where
  main
  elaborated
  computableWitnesses := by computable_witnesses [advance]
  Assumptions := Address.Bounded
  Spec := Spec
  soundness := by
    circuit_proof_start [main,advance,Gadgets.IsZeroField.circuit]
    apply of_tests _ _ _ h_assumptions <;> tauto
  completeness := by
    circuit_proof_start [main,advance,Gadgets.IsZeroField.circuit]

/-- Two zero tests use two witness cells each. The three result limbs are expressions. -/
@[circuit_norm] theorem localLength (a : Var (fields 3) (ZMod p)) : circuit.localLength a = 4 := rfl

/-- The physical row has three input cells and four auxiliary cells. -/
theorem width : (circuit (p := p)).isGeneralFormalCircuit.size = 7 := by
  rw [GeneralFormalCircuit.size_eq]
  rfl

/-- The complete physical interaction inventory is empty at every row offset. -/
theorem interactions (a : Var (fields 3) (ZMod p)) (n : ℕ) : ((main a).operations n).interactions = [] :=
  circuit.base.interactions_eq_nil_of_channels_eq_nil rfl a n

omit [Fact (2^17 < p)] in
/-- The zero tests generate only witnesses and assertions, including under either carry. -/
theorem lookups (a : Var (fields 3) (ZMod p)) (n : ℕ) : ((main a).operations n).lookups = [] := by
  simp [main,Gadgets.IsZeroField.circuit,Gadgets.Equality.main,Operations.lookups,circuit_norm]

end SP1Clean.AddressSuccessor
