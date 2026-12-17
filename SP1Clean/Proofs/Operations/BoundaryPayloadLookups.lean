module

public import SP1Clean.Proofs.Operations.BoundaryPayloadPhysical
import ToClean.Air.LookupFree

/-! # Local lookup independence of the five signed payload components

Each range and population check uses arithmetic constraints on the same row.
This permits the native witness installer to unify the tables' prover data.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat

private theorem clock (r : Var ClockParts SP1Field) (n : ℕ) : ((ClockParts.main r).operations n).lookups = [] := by
  simp [ClockParts.main,Gadgets.ToBits.rangeCheck,Gadgets.toBits,circuit_norm,Operations.lookups]

private theorem add (r : Var AddressSum.Inputs SP1Field) (n : ℕ) : ((AddressSum.main r).operations n).lookups = [] := by
  simp [AddressSum.main,WordRangeCheck.circuit,Gadgets.Equality.main,circuit_norm,Operations.lookups]

private theorem count (r : Var Word SP1Field) (n : ℕ) : ((WordCount.main r).operations n).lookups = [] := by
  simp [WordCount.main,WriteEffects.WordOctets.circuit,Gadgets.IsZeroField.circuit,Gadgets.Equality.main,circuit_norm,Operations.lookups]

private theorem ceiling (l : ℕ) (r : Var (fields 3) SP1Field) (n : ℕ) : ((CumulativeBudget.main l r).operations n).lookups = [] := by
  simp [CumulativeBudget.main,WordRangeCheck.circuit,AddressOrder.circuit,Gadgets.IsZeroField.circuit,Gadgets.Equality.main,Gadgets.ToBits.rangeCheck,Gadgets.toBits,circuit_norm,Operations.lookups]

private theorem amount (l : ℕ) (r : Var Step SP1Field) (n : ℕ) : ((main l r).operations n).lookups = [] := by
  simp [main,AddressSum.circuit,add,CumulativeBudget.circuit,ceiling,circuit_norm,Operations.lookups]

theorem ram_lookups : (ramComponent (p := SP1Prime)).operations.lookups = [] := by
  apply Component.lookups_eq_nil_of_main
  intro r n
  change ((ramMain r).operations n).lookups = []
  simp [ramMain,ClockParts.circuit,clock,WordCount.circuit,count,circuit_norm,Operations.lookups]

theorem host_lookups : (hostComponent (p := SP1Prime)).operations.lookups = [] := by
  apply Component.lookups_eq_nil_of_main
  intro r n
  change ((hostMain r).operations n).lookups = []
  simp [hostMain,ClockParts.circuit,clock,WordRangeCheck.circuit,AddressSum.circuit,add,WriteEffects.flagsCircuit,WriteEffects.flagsMain,
    Gadgets.IsZeroField.circuit,Gadgets.Equality.main,circuit_norm,Operations.lookups]

theorem part_lookups : (partComponent (p := SP1Prime)).operations.lookups = [] := by
  apply Component.lookups_eq_nil_of_main
  intro r n
  change ((partMain r).operations n).lookups = []
  simp [partMain,AddressSum.circuit,add,Gadgets.Equality.main,circuit_norm,Operations.lookups]

theorem retirement_lookups (limit : ℕ) : (retirementComponent limit (p := SP1Prime)).operations.lookups = [] := by
  apply Component.lookups_eq_nil_of_main
  intro r n
  change ((retirementMain limit r).operations n).lookups = []
  simp [retirementMain,AddressSum.circuit,add,WordRangeCheck.circuit,AddressOrder.circuit,Gadgets.IsZeroField.circuit,Gadgets.ToBits.rangeCheck,Gadgets.toBits,Gadgets.Equality.main,circuit,amount,circuit_norm,Operations.lookups]

theorem endpoints_lookups (limit initial final : ℕ) : (endpointsComponent limit initial final (p := SP1Prime)).operations.lookups = [] := by
  apply Component.lookups_eq_nil_of_main
  intro r n
  change ((endpointsMain limit initial final r).operations n).lookups = []
  simp [endpointsMain,WordRangeCheck.circuit,circuit_norm,Operations.lookups]

end SP1Clean.BoundaryPayload
