module

public import SP1Clean.Export.BoundaryPayloadProjection
public import SP1Clean.Export.BoundaryPayloadSourceRecords
import SP1Clean.Proofs.Operations.BoundaryPayloadLookups
public import SP1Clean.Proofs.Completeness.BoundaryPayloadTables
public import SP1Clean.Proofs.Completeness.BoundaryPayloadEndpointTable
import SP1Clean.Export.HintOccupancyProjection

/-! # Constructing and installing the physical signed-cut witness

Given the original native witness and an ordered tape of contributing retirements,
the compiler constructs the five native tables, retags the original source ports,
and installs a single prover-data image over the resulting registry.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat WitnessGeneration BoundaryPayload
variable (ctx : InstalledAssembly.Context)

/-- All signed source and receipt rows extracted from the original physical trace. -/
structure Inputs where
  /-- One receiver input per active RAM publisher, in source enumeration order. -/
  ram : List (Ram SP1Field)
  /-- One receiver input per active HINT_READ or WRITE header. -/
  host : List (Host SP1Field)
  /-- Receipts grouped by retirement clock for the prefix and cut tables. -/
  groups : List RetirementGroup

/-- Read only the existing active ports to produce the two source receiver tables. -/
@[expose] def receiverInputs (w : EnsembleWitness (prior ctx)) (groups : List RetirementGroup) : Inputs :=
  ⟨(ramRecords ctx w).map Ram.encode,(hostRecords ctx w).map Host.fromHeader,groups⟩

/-- A prefix row for each original occurrence across all contributing retirements. -/
@[expose] def Inputs.parts (input : Inputs) := input.groups.flatMap RetirementGroup.parts

/-- Exact executable guards needed by the four UInt64-indexed native dynamic tables. -/
@[expose] def Inputs.Fits (input : Inputs) := demandHeight input.ram.length ≤ UInt64.size ∧ demandHeight input.host.length ≤ UInt64.size ∧
  demandHeight input.parts.length ≤ UInt64.size ∧ demandHeight (compileRetirements 0 input.groups).length ≤ UInt64.size
instance (input : Inputs) : Decidable input.Fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Construct all five original native components from the payload rows and the public endpoint sizes. -/
@[expose] def addedTables (data : ProverData SP1Field) (input : Inputs) (fit : input.Fits) : List (Table SP1Field) :=
  [ramTable input.ram data fit.1,hostTable input.host data fit.2.1,partTable input.parts data fit.2.2.1,
   retirementTable ctx.limits.boundaryBytes (compileRetirements 0 input.groups) data fit.2.2.2,
   endpointTable ctx.limits.boundaryBytes (ctx.source.resources .boundaryBytes) (ctx.target.resources .boundaryBytes)
     (finalRank 0 input.groups) data]

theorem added_components (data : ProverData SP1Field) (input : Inputs) (fit : input.Fits) :
    (addedTables ctx data input fit).map Table.component = extra ctx := by
  simp only [addedTables, List.map_cons, List.map_nil, ramTable_component, hostTable_component,
    partTable_component, retirementTable_component]
  rfl

attribute [local irreducible] HintPeaks.assembly marked assembly

/-- Install the constructed arrays on the same old witness and public input. -/
@[expose] def extendWitness (w : EnsembleWitness (prior ctx)) (input : Inputs) (fit : input.Fits) : EnsembleWitness (assembly ctx) :=
  (appended ctx).extend ((preserved ctx).symm.transport w) (addedTables ctx w.data input fit) (added_components ctx w.data input fit)

/-- The data-only extension has a single failure case, an unrepresentable actual native table height. -/
@[expose] def compilePayload? (w : EnsembleWitness (prior ctx)) (groups : List RetirementGroup) : Option (EnsembleWitness (assembly ctx)) :=
  let input := receiverInputs ctx w groups
  if h : input.Fits then some (extendWitness ctx w input h) else none

/-- Every original verifier channel and raw local constraint still uses the original physical rows. -/
theorem lookupFree : LookupFree (assembly ctx).tables := by
  rw [(appended ctx).tables]
  apply ((preserved ctx).lookupFree (HintPeaks.lookupFree ctx)).append
  apply LookupFree.cons _ (LookupFree.cons _ (LookupFree.cons _ (LookupFree.cons _ (LookupFree.cons _ LookupFree.nil))))
  · exact ram_lookups
  · exact host_lookups
  · exact part_lookups
  · exact retirement_lookups _
  · exact endpoints_lookups ..

end SP1Clean.Export.NativeShard.SpatialReads.Payload
