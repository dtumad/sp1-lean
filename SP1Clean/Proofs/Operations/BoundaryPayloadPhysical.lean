module

public import SP1Clean.Native.Operations.BoundaryPayloadEndpoints
public import SP1Clean.Native.Operations.BoundaryPayloadHost
public import SP1Clean.Native.Operations.BoundaryPayloadRam
public import SP1Clean.Math.SP1Field
import ToClean.Circuit.EmptyChannelInterface

/-! # Complete physical ledgers of the five payload receivers

These lists count each guarded occurrence, including disabled rows, directly from
the operations installed in the verifier. The RAM publication is the very output
of its two local word-population checks.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat

private theorem add_quiet (s : Var AddressSum.Inputs SP1Field) (off : ℕ) :
    FlatOperation.interactions (AddressSum.circuit.toSubcircuit off s).ops.toFlat = [] := by
  rw [FormalAssertion.toSubcircuit_interactions]
  exact AddressSum.interactions _ _

private theorem word_quiet (s : Var Word SP1Field) (off : ℕ) :
    FlatOperation.interactions (WordRangeCheck.circuit.toSubcircuit off s).ops.toFlat = [] := by
  rw [FormalAssertion.toSubcircuit_interactions]
  exact WordRangeCheck.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl _ _

private theorem clock_quiet (s : Var ClockParts SP1Field) (off : ℕ) :
    FlatOperation.interactions (ClockParts.circuit.toSubcircuit off s).ops.toFlat = [] := by
  rw [FormalAssertion.toSubcircuit_interactions]
  exact ClockParts.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl _ _

/-- A RAM row receives its own original transfer and returns its checked contribution. -/
theorem ram_ledger (r : Var Ram SP1Field) (off : ℕ) : ((ramMain r).operations off).interactions =
    [(ramChannel.pulledIf r.active r.transfer).toRaw,
     (contributionChannel.pushedIf r.active ((ramMain r).output off)).toRaw] := by
  have quiet (w : Var Word SP1Field) (n : ℕ) :
      FlatOperation.interactions (WordCount.circuit.toSubcircuit n w).ops.toFlat = [] := by
    rw [GeneralFormalCircuit.toSubcircuit_interactions]
    exact WordCount.interactions _ _
  simp only [ramMain,circuit_norm,clock_quiet,quiet,List.nil_append]
  simp only [FormalAssertion.toSubcircuit_interactions]
  rfl

/-- Each header supplies exactly one source and one signed contribution. -/
theorem host_ledger (r : Var Host SP1Field) (off : ℕ) : ((hostMain r).operations off).interactions =
    [(headerChannel.pulledIf r.active r.header).toRaw,(contributionChannel.pushedIf r.active r.receipt).toRaw] := by
  have flags (tag : Expression SP1Field) (n : ℕ) :
      FlatOperation.interactions (WriteEffects.flagsCircuit.toSubcircuit n tag).ops.toFlat = [] := by
    rw [GeneralFormalCircuit.toSubcircuit_interactions]
    exact WriteEffects.flagsCircuit.base.interactions_eq_nil_of_channels_eq_nil rfl _ _
  simp only [hostMain,circuit_norm,clock_quiet,word_quiet,flags,add_quiet,List.nil_append]
  simp only [FormalAssertion.toSubcircuit_interactions]
  rfl

/-- Both alternatives for the next group prefix retain their original activity bits. -/
theorem part_ledger (r : Var Part SP1Field) (off : ℕ) : ((partMain r).operations off).interactions =
    [(contributionChannel.pulledIf r.active r.receipt).toRaw,(prefixChannel.pulledIf r.active r.before).toRaw,
     (prefixChannel.pushedIf r.more r.next).toRaw,(summaryChannel.pushedIf r.last r.next).toRaw] := by
  have eq (s : Var (ProvablePair (fields 3) (fields 3)) SP1Field) (n : ℕ) :
      FlatOperation.interactions ((Gadgets.Equality.circuit (fields 3)).toSubcircuit n s).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact (Gadgets.Equality.circuit (fields 3)).base.interactions_eq_nil_of_channels_eq_nil rfl _ _
  simp only [partMain,circuit_norm,add_quiet,eq,List.nil_append]
  simp only [FormalAssertion.toSubcircuit_interactions]
  rfl

/-- The summary, empty prefix and both complete cuts are the only retirement interactions. -/
theorem retirement_ledger (limit : ℕ) (r : Var Retirement SP1Field) (off : ℕ) :
    ((retirementMain limit r).operations off).interactions =
      [(summaryChannel.pulledIf r.active r.summary).toRaw,(prefixChannel.pushedIf r.active r.start).toRaw,
       (cutChannel.pulledIf r.active (r.previousRank,r.change.amounts.before)).toRaw,
       (cutChannel.pushedIf r.active (r.nextRank,r.change.amounts.after)).toRaw] := by
  have order (s : Var AddressOrder.Inputs SP1Field) (n : ℕ) :
      FlatOperation.interactions (AddressOrder.circuit.toSubcircuit n s).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact AddressOrder.circuit.base.interactions_eq_nil_of_channels_eq_nil rfl _ _
  have step (s : Var Step SP1Field) (n : ℕ) : FlatOperation.interactions ((circuit limit).toSubcircuit n s).ops.toFlat = [] := by
    rw [FormalAssertion.toSubcircuit_interactions]
    exact (circuit limit).base.interactions_eq_nil_of_channels_eq_nil rfl _ _
  simp only [retirementMain,circuit_norm,add_quiet,word_quiet,order,step,List.nil_append]
  simp only [FormalAssertion.toSubcircuit_interactions]
  rfl

/-- The mandatory terminal row receives the final cut and publishes the public starting state. -/
theorem endpoints_ledger (limit initial final : ℕ) (r : Var Endpoints SP1Field) (off : ℕ) :
    ((endpointsMain limit initial final r).operations off).interactions =
      [(cutChannel.pulled (r.1,const (Address.ofNat final))).toRaw,
       (cutChannel.pushedIf r.2 (const (Address.ofNat 0),const (Address.ofNat initial))).toRaw] := by
  simp only [endpointsMain,circuit_norm,word_quiet,List.nil_append]

end SP1Clean.BoundaryPayload
