/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootSlotBounds
import SP1Clean.Export.BoundaryPayloadReceiverCapacity
import ToClean.Air.DemandHeightInterval

/-! # Charging the signed payload tables to the original publishers

Every retirement group has a nonempty bucket, and its parts retain the exact
contribution multiplicities. The two publisher budgets therefore suffice for
the receiver, prefix and summary tables under power-of-two padding.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WitnessGeneration
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

open BoundaryPayload
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  {prior : EnsembleWitness (Payload.prior ctx)}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
  (made : SparseTape.compileHintPeaks? ctx events = some prior)

private theorem sourceCells (f : Payload.Publisher) :
    (prior.tables.map Table.table)[Payload.position f]? = some ((Payload.sourceSlot ctx f).table prior).table :=
  (Payload.sourceSlot ctx f).rows_lookup prior

private def calls (limits : ResourceLimits) := min (2^16) (demandHeight limits.events)

include execution preset made in
private theorem callSites (f : HostSources.Family) : (Payload.hostOccurrences ctx prior f).length ≤ calls ctx.limits := by
  obtain ⟨read,write,r,w⟩ := Payload.compiled_host_sites execution preset made
  cases f
  · exact le_min r (read.trans_le (demandHeight_mono ((List.length_filterMap_le ..).trans execution.1.1.work.1)))
  · exact le_min w (write.trans_le (demandHeight_mono ((List.countP_le_length ..).trans execution.1.1.work.1)))

/-- HINT_READ and WRITE headers each count at most one call per retirement. -/
def publisher (f : HostSources.Family) : Rule where
  position := Payload.position (.inr f)
  height c := calls c.limits
  covers := by
    intro c hs w preset built
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨base,generated,kept⟩ := compiled_prior_cells (compileOpened?_rows built)
    have inside : Payload.position (.inr f) < base.tables.length := by
      rw [← base.same_length,HintPeaks.table_count]
      cases f <;> decide
    apply ofCells ((kept _ inside).trans (sourceCells (.inr f)))
    exact (List.length_map ..).symm.trans_le (callSites run preset generated f)

/-- A delegated host header retains the position of its installed publisher. -/
theorem publisher_position (f : HostSources.Family) :
    (publisher f).position = Payload.position (.inr f) := by rfl

/-- Per-word publishers take one physical row per eight bytes, plus padding. -/
@[expose] def hintWords (last : Bool) : Rule where
  position := Payload.position (.inl (.hint last))
  height c := c.limits.writeBytes / 4
  covers := by
    intro c hs w preset built
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨base,generated,kept⟩ := compiled_prior_cells (compileOpened?_rows built)
    have inside : Payload.position (.inl (.hint last)) < base.tables.length := by
      rw [← base.same_length,HintPeaks.table_count]
      cases last <;> decide
    apply ofCells ((kept _ inside).trans (sourceCells (.inl (.hint last))))
    have bound : 4 * Payload.hintRamSites _ base ≤ c.limits.writeBytes :=
      (Payload.compiled_ram_sites run preset generated).2.trans (run.1.1.2.2.1 .writeBytes)
    unfold Payload.hintRamSites at bound
    have one : (Payload.ramOccurrences _ base (.hint last)).length ≤ c.limits.writeBytes / 4 := by
      cases last <;> omega
    exact (List.length_map ..).symm.trans_le one

private def receiverBudget (limits : ResourceLimits) (i : Fin 5) : Nat :=
  let ram := 2 * limits.events + limits.writeBytes / 4
  let host := 2 * calls limits
  match i.val with
  | 0 => demandHeight ram
  | 1 => demandHeight host
  | 4 => 1
  | _ => demandHeight (ram + host)

private theorem addedHeights (data : ProverData SP1Field) (input : Payload.Inputs) (fit : input.Fits) :
    (Payload.addedTables ctx data input fit).map Table.length =
      [demandHeight input.ram.length,demandHeight input.host.length,
       demandHeight input.parts.length,demandHeight input.groups.length,1] := by
  have ram := congrArg List.length (ramTable_inputs input.ram data data fit.1)
  have host := congrArg List.length (hostTable_inputs input.host data data fit.2.1)
  have part := congrArg List.length (partTable_inputs input.parts data data fit.2.2.1)
  have summary := congrArg List.length
    (retirementTable_inputs ctx.limits.boundaryBytes (compileRetirements 0 input.groups) data data fit.2.2.2)
  rw [List.length_map] at ram host part summary
  replace ram := ram.trans (WitnessGeneration.demandRows_length input.ram Ram.padding)
  replace host := host.trans (WitnessGeneration.demandRows_length input.host Host.padding)
  replace part := part.trans (WitnessGeneration.demandRows_length input.parts Part.padding)
  replace summary := summary.trans (WitnessGeneration.demandRows_length (compileRetirements 0 input.groups) Retirement.padding)
  replace summary := summary.trans (congrArg demandHeight (compileRetirements_length ..))
  simp only [Payload.addedTables,List.map_cons,List.map_nil,Table.length,ram,host,part,summary]
  rfl

include execution preset made in
private theorem addedFits (data : ProverData SP1Field) (fit : (Payload.scheduledInputs ctx prior).Fits) (i : Fin 5)
    (h : Nat) (found : ((Payload.addedTables ctx data _ fit).map Table.length)[i.val]? = some h) :
    h ≤ receiverBudget ctx.limits i := by
  let input := Payload.scheduledInputs ctx prior
  have live (g : RetirementGroup) (member : g ∈ input.groups) : g.receipts ≠ [] := by
    have included := List.mem_map_of_mem (f := RetirementGroup.receipts) member
    change g.receipts ∈ (compileGroups _ (clockGroups (Payload.receiverReceipts input.ram input.host))).map _ at included
    rw [compileGroups_receipts] at included
    exact (clockGroups_members included).1
  have receipts := (Payload.scheduled_receipts ctx prior).length_eq
  change (input.groups.flatMap RetirementGroup.receipts).length = (Payload.receiverReceipts input.ram input.host).length at receipts
  rw [Payload.receiverReceipts,List.length_append,List.length_map,List.length_map] at receipts
  obtain ⟨ram,host⟩ := Payload.original_site_bounds ctx prior
  obtain ⟨ordinary,words⟩ := Payload.compiled_ram_sites execution preset made
  have ordinary' := ordinary.trans (Nat.mul_le_mul_left _ execution.1.1.work.1)
  have words' : 4 * Payload.hintRamSites ctx prior ≤ ctx.limits.writeBytes := words.trans (execution.1.1.2.2.1 .writeBytes)
  have ramFit : input.ram.length ≤ 2 * ctx.limits.events + ctx.limits.writeBytes / 4 :=
    (List.length_map ..).trans_le (ram.trans (by omega))
  have hostFit : input.host.length ≤ 2 * calls ctx.limits := by
    rw [two_mul]
    exact (List.length_map ..).trans_le (host.trans (Nat.add_le_add
      (callSites execution preset made .hintRead) (callSites execution preset made .write)))
  have all := receipts.trans_le (Nat.add_le_add ramFit hostFit)
  have parts : input.parts.length ≤ _ := (Payload.parts_length input.groups).trans_le all
  have groups := (Payload.groups_le_receipts input.groups live).trans all
  rw [addedHeights] at found
  fin_cases i
  · exact (Option.some.inj found).symm.trans_le (demandHeight_mono ramFit)
  · exact (Option.some.inj found).symm.trans_le (demandHeight_mono hostFit)
  · exact (Option.some.inj found).symm.trans_le (demandHeight_mono parts)
  · exact (Option.some.inj found).symm.trans_le (demandHeight_mono groups)
  · exact (Option.some.inj found).symm.le

include execution preset in
private theorem compiledFits {out : EnsembleWitness (Payload.assembly ctx)}
    (compiled : SparseTape.compileBoundary? ctx events = some out)
    (i : Fin 5) (h : Nat) (found : out.heights[125 + i.val]? = some h) :
    h ≤ receiverBudget ctx.limits i := by
  unfold SparseTape.compileBoundary? at compiled
  obtain ⟨base,generated,added⟩ := Option.bind_eq_some_iff.mp compiled
  let input := Payload.scheduledInputs ctx base
  change (if fit : input.Fits then some (Payload.extendWitness ctx base input fit) else none) = some out at added
  split at added
  next fit =>
    cases Option.some.inj added
    have length : base.heights.length = 125 := by
      rw [EnsembleWitness.heights,List.length_map,← base.same_length,HintPeaks.table_count]
    rw [Payload.extendWitness,Ensemble.AppendedTables.extend_heights,Ensemble.SameRows.heights,
      List.getElem?_append_right (by omega),length,Nat.add_sub_cancel_left] at found
    exact addedFits execution preset generated _ fit i h found
  next => contradiction

/-- The four ordered payload tables and their singleton cut. -/
def receiver (i : Fin 5) : Rule where
  position := 125 + i.val
  height c := receiverBudget c.limits i
  covers := by
    intro c hs w preset built
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    exact compiledFits run preset (compileOpened?_rows built) i

/-- The payload receivers occupy the five appended tables. -/
theorem receiver_position (i : Fin 5) : (receiver i).position = 125 + i.val := by rfl

end SP1Clean.Export.BootExecution.SlotCapacity
