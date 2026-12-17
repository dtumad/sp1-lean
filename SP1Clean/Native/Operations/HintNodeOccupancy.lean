module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Operations.AddressSuccessor
public import SP1Clean.Native.Operations.CumulativeBudget
public import SP1Clean.Native.Operations.WriteAllocation
public import SP1Clean.Semantics.Resources.HintQueueOccupancy
import ToClean.Circuit.EmptyChannelInterface

/-! # Live occupancy at an immutable hint allocation

One allocation prepends its unpadded byte length to a previously authenticated suffix.
The public limits are arbitrary naturals. All represented sums and comparisons are exact
in the naturals, including when a public limit exceeds the three-limb representation.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy

open Circuit Semantics Semantics.HintQueue

/-- Canonical limb representations of the two suffix sums published at a pointer. -/
structure Totals (F : Type) where
  /-- Number of buffers reachable from the pointer. -/
  count : fields 3 F
  /-- Number of unpadded bytes reachable from the pointer. -/
  bytes : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Totals

/-- One parent suffix, one immutable node's unpadded length and the child suffix. -/
structure Inputs (F : Type) where
  /-- Sums at the tail pointer. -/
  prior : Totals F
  /-- Length read directly from the allocation step. -/
  length : fields 3 F
  /-- Sums at the newly allocated pointer. -/
  next : Totals F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Bind the length argument directly to the same node used by the allocation cursor. -/
@[expose] def atStep {F : Type} (r : WriteAllocation.Step F) (prior next : Totals F) : Inputs F :=
  ⟨prior,r.length,next⟩

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The mathematical suffix sums encoded by these limbs. -/
@[expose] def Totals.value (x : Totals (ZMod p)) : Occupancy := ⟨Address.toNat x.count,Address.toNat x.bytes⟩

/-- Encode a mathematical suffix in the two three-limb quantities. -/
@[expose] def Totals.encode (v : Occupancy) : Totals (ZMod p) := ⟨Address.ofNat v.count,Address.ofNat v.bytes⟩

/-- Natural succession and byte addition, together with both inclusive public limits. -/
structure Spec (limits : ResourceLimits) (r : Inputs (ZMod p)) : Prop where
  /-- Child count has a canonical limb representation. -/
  countBounded : Address.Bounded r.next.count
  /-- Every node contributes one buffer, including an empty buffer. -/
  count : Address.toNat r.next.count = Address.toNat r.prior.count + 1
  /-- The checked byte sum includes canonical operands and result. -/
  bytes : AddressSum.Spec ⟨r.prior.bytes,r.length,r.next.bytes⟩
  /-- The resulting count is within the actual public ceiling. -/
  countLimit : Address.toNat r.next.count ≤ limits.liveHints
  /-- The resulting unpadded byte sum is within the actual public ceiling. -/
  byteLimit : Address.toNat r.next.bytes ≤ limits.liveHintBytes

/-- Check the canonical suffix supplied by the parent and the two true natural sums. -/
@[expose] def main (limits : ResourceLimits) (r : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let count ← AddressSuccessor.circuit r.prior.count
  assertion (Gadgets.Equality.circuit (fields 3)) (count,r.next.count)
  assertion (CumulativeBudget.circuit limits.liveHints) r.next.count
  assertion AddressSum.circuit ⟨r.prior.bytes,r.length,r.next.bytes⟩
  assertion AddressOrder.circuit ⟨r.next.bytes,const (CumulativeBudget.ceiling limits.liveHintBytes)⟩

instance elaborated (limits : ResourceLimits) : ElaboratedCircuit (ZMod p) Inputs unit (main limits) := by
  unfold main
  elaborate_circuit

/-- A canonical parent count suffices. The bundled assertions check the byte operands
and both child quantities locally. -/
@[expose] def circuit (limits : ResourceLimits) : FormalAssertion (ZMod p) Inputs where
  main := main limits
  elaborated := elaborated limits
  Assumptions r := Address.Bounded r.prior.count
  Spec := Spec limits
  soundness := by
    circuit_proof_start [main,AddressSuccessor.circuit,Gadgets.Equality.circuit,CumulativeBudget.circuit,AddressSum.circuit,AddressOrder.circuit]
    simp only [Vector.map_id'] at h_holds
    obtain ⟨succ,same,cap,sum,order⟩ := h_holds
    have inc := (succ h_assumptions).value
    rw [same] at inc
    exact ⟨cap.1,inc,sum,cap.2,(CumulativeBudget.within sum.2.2.1 _).mp (order ⟨sum.2.2.1,Address.bounded_ofNat _⟩)⟩
  completeness := by
    circuit_proof_start [main,AddressSuccessor.circuit,Gadgets.Equality.circuit,CumulativeBudget.circuit,AddressSum.circuit,AddressOrder.circuit]
    simp only [Vector.map_id']
    have step := h_env h_assumptions
    have bound := step.bounded.mpr (h_spec.count ▸ Address.toNat_lt h_spec.countBounded)
    have eq := (Address.ofNat_toNat bound).symm.trans
      ((congrArg (Address.ofNat (p := p)) (step.value.trans h_spec.count.symm)).trans (Address.ofNat_toNat h_spec.countBounded))
    exact ⟨h_assumptions,eq,⟨h_spec.countBounded,h_spec.countLimit⟩,h_spec.bytes,
      ⟨h_spec.bytes.2.2.1,Address.bounded_ofNat _⟩,(CumulativeBudget.within h_spec.bytes.2.2.1 _).mpr h_spec.byteLimit⟩

omit [Fact p.Prime] [Fact (2^17 < p)] in
/-- The checked allocation prepends exactly its real buffer to the represented suffix. -/
theorem Spec.prepend {limits : ResourceLimits} {r : WriteAllocation.Step (ZMod p)}
    {prior next : Totals (ZMod p)} {bytes : Bytes} {tail : List Bytes}
    (ok : Spec limits (atStep r prior next)) (parent : prior.value = Occupancy.ofHints tail)
    (length : Address.toNat r.length = bytes.length) :
    next.value = Occupancy.ofHints (bytes :: tail) ∧ QueueFits limits (bytes :: tail) := by
  have count := congrArg Occupancy.count parent
  have total := congrArg Occupancy.bytes parent
  change Address.toNat prior.count = tail.length at count
  change Address.toNat prior.bytes = (tail.map List.length).sum at total
  have childCount : Address.toNat next.count = (bytes :: tail).length := ok.count.trans (congrArg (·+1) count)
  have childBytes : Address.toNat next.bytes = bytes.length + (tail.map List.length).sum := by
    exact ok.bytes.2.2.2.trans ((congrArg₂ (·+·) total length).trans (Nat.add_comm ..))
  refine ⟨congrArg₂ Occupancy.mk childCount childBytes,childCount ▸ ok.countLimit,?_⟩
  change bytes.length + (tail.map List.length).sum ≤ limits.liveHintBytes
  exact childBytes ▸ ok.byteLimit

omit [Fact (2^17 < p)] in
/-- Actual guarded allocation rows carry a canonical three-limb byte length in the
same immutable node record used by the contents and word ledgers. -/
theorem step_length_bounded {r : WriteAllocation.Step (ZMod p)} (valid : r.Valid) :
    Address.Bounded r.length := by
  have word := valid.2.1.2.2.2.2.1.2.2.2
  intro i
  fin_cases i <;> first | exact word 0 | exact word 1 | exact word 2

/-- Encode the genuine parent and child in a physical allocation row. Arbitrary natural public
limits are compared against the actual representable child, without truncating the sum. -/
theorem ofHints {limits : ResourceLimits} (r : WriteAllocation.Step (ZMod p)) (valid : r.Valid)
    (bytes : Bytes) (tail : List Bytes) (length : Address.toNat r.length = bytes.length)
    (fits : QueueFits limits (bytes :: tail)) (count : (bytes :: tail).length < 2^48)
    (total : ((bytes :: tail).map List.length).sum < 2^48) :
    Spec limits (atStep r (Totals.encode (Occupancy.ofHints tail)) (Totals.encode (Occupancy.ofHints (bytes :: tail)))) := by
  obtain ⟨countCap,byteCap⟩ := fits
  change tail.length+1 ≤ limits.liveHints at countCap
  change bytes.length + (tail.map List.length).sum ≤ limits.liveHintBytes at byteCap
  change tail.length+1 < 2^48 at count
  change bytes.length + (tail.map List.length).sum < 2^48 at total
  refine ⟨Address.bounded_ofNat _,?_,⟨Address.bounded_ofNat _,step_length_bounded valid,Address.bounded_ofNat _,?_⟩,?_,?_⟩
  all_goals simp only [atStep,Totals.encode,Occupancy.ofHints,List.length_cons,List.map_cons,List.sum_cons,
    Address.toNat_ofNat _ count,Address.toNat_ofNat _ (by omega : tail.length < 2^48),
    Address.toNat_ofNat _ total,Address.toNat_ofNat _ (by omega : (tail.map List.length).sum < 2^48),length]
  all_goals omega

/-- Native and fixed-provider presets admit every represented live peak: both public
work limits fit the field, which is smaller than the limb representation. -/
theorem ofHints_native {limits : ResourceLimits} (native : limits.LE (.native SP1Prime))
    (r : WriteAllocation.Step (ZMod SP1Prime)) (valid : r.Valid) (bytes : Bytes) (tail : List Bytes)
    (length : Address.toNat r.length = bytes.length) (fits : QueueFits limits (bytes :: tail)) :
    Spec limits (atStep r (Totals.encode (Occupancy.ofHints tail)) (Totals.encode (Occupancy.ofHints (bytes :: tail)))) := by
  exact ofHints r valid bytes tail length fits (fits.1.trans_lt (native.2.2.2.2.2.1.trans_lt (by decide)))
    (fits.2.trans_lt (native.2.2.2.2.2.2.1.trans_lt (by decide)))

/-- The local arithmetic pays no interaction occurrences; the parent and child
receipts belong to the physical table that uses this assertion. -/
theorem interactions (limits : ResourceLimits) (r : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main limits r).operations offset).interactions = [] :=
  (circuit (p := p) limits).base.interactions_eq_nil_of_channels_eq_nil rfl r offset

end SP1Clean.HintNodeOccupancy
