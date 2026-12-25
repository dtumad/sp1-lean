module

public import SP1Clean.Export.SpatialHostResourceCompilation
public import SP1Clean.Export.SpatialReadCompilation
import SP1Clean.Proofs.Completeness.HintHandlerTransfers

/-! # The original mixed compiler supplies the two-resource input contract

The generated HINT header sequence carries x11 from the interpreted call at each cut.
Its span count includes one final word even for empty and eight-byte-aligned payloads.
The registered table's mandatory power-of-two padding issues no extra work.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat WitnessGeneration CumulativeBudget Semantics Soundness TraceGen FormalModel.Shard Machine WriteProbe.AccessInventory
attribute [local instance 2000] FiniteField.instDecidableEq
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

private theorem read_valid {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) :
    ∀ r ∈ HintHandlers.readRows (HintHandlers.history image source events), HostHintReadChip.Spec r := by
  intro r member
  obtain ⟨row,mem,has⟩ := List.mem_filterMap.mp member
  have valid := HintHandlers.history_honest run row mem
  cases row with
  | length => contradiction
  | read i => exact Option.some.inj has ▸ valid.2

/-- In the constructed witness the source sums count both release-semantic resources
exactly; the genuine HINT header stamp/amounts are canonical on every active row. -/
theorem compiled_hint_inputs {w : EnsembleWitness (base ctx)} {data}
    {run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events}
    (physical : HintReadRows (ctx := ctx) (w.tables.map Table.table) run data) :
    (hintWork ctx w).length ≤ 2^16 ∧
    (∀ r ∈ hintWork ctx w, r.2 = 1 → Address.Bounded r.1.2) ∧
    8 * activeReads (hintWork ctx w) = executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes := by
  let xs := HintHandlers.readRows (HintHandlers.history ctx.image ctx.source events)
  let t := (hintSlot ctx).table w
  let generated := HintHandlers.readTable run data
  have height := HintHandlers.tables_heights run data
  have inside : 63 < w.tables.length := by rw [← w.same_length,withEventCounter_count]; decide
  have cells : t.table = generated.table := by
    have found := physical.handler
    rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at found
    exact Option.some.inj found
  have original : t.table.map (fun cells => HostHintReadChip.component.rowInput (Environment.fromArray cells t.data)) = guardedRows xs := by
    rw [cells]
    exact Table.build_inputs HostHintReadChip.component _ _ _ ((guardedRows_length xs).le.trans (height.1.symm.le.trans (height.2.1.trans (by decide))))
      trivial (HostHintReadChip.component.inputData_consistent _ data) t.data
  let charge (r : HostHintReadChip.RowInput SP1Field) := (HintSource.receipt r.1,r.2)
  have issued : hintWork ctx w = (guardedRows xs).map charge := by
    rw [← original]
    change _ = (t.table.map (fun row => valueFromOffset HintSource.Input 0 (t.environment row))).map charge
    rw [List.map_map]
    rfl
  have bounded := read_valid run
  have spans (r) (m : r ∈ xs) : HintReadSpan.Spec r.span := (bounded r m).2.2.2.2.2.2.2.1
  have active : (guardedRows (F := SP1Field) xs).filter (fun r => decide (r.2 = 1)) = xs.map (fun r => (r,1)) := by
    simp [guardedRows_eq,List.filter_map,Function.comp_def]
  have sizes (r) (m : r ∈ xs) : Address.toNat r.span.count = Word.toNat r.call.arg2 / 8 + 1 := by
    rw [(spans r m).2.2.2.2.2.2,(bounded r m).2.2.2.1]
  rw [issued]
  refine ⟨?_,?_,?_⟩
  · simp only [List.length_map,guardedRows_length]; exact height.1.symm.le.trans height.2.1
  · intro r member
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp member
    intro one
    have on := (guardedRows_all (F := SP1Field) (fun x => Address.Bounded x.span.count) (fun x m => (spans x m).2.2.2.2.2.1) a mem).2 one
    exact on
  · have declared := HintHandlers.readRows_lengths run
    have normalized := List.map_congr_left sizes
    rw [HintReadDemand.writeBytes run.1.2]
    apply congrArg (8 * ·)
    simp only [activeReads,List.filter_map,charge,Function.comp_def,active,List.map_map,HintSource.receipt]
    rw [normalized,← declared,HintReadDemand.continuing,List.map_map,List.length_map]
    change (xs.map (fun r => Word.toNat r.call.arg2 / 8 + 1)).sum =
      (xs.map (fun r => Word.toNat r.call.arg2 / 8)).sum + xs.length
    induction xs with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

/-- The release execution and its native preset provide every compiler bound on this one
121-table witness. The HINT charge is the original execution's padded byte use divided by eight. -/
theorem compiled_inputs (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {data : ProverData SP1Field}
    {run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events}
    {mixed packets hint original registered} {w : EnsembleWitness (base ctx)} {b}
    (rows : CompiledRows (ctx := ctx) run mixed packets data hint original registered w b) : CompilerInputs ctx w := by
  obtain ⟨hh,hw,exactWords⟩ := compiled_hint_inputs rows.hintRows
  have limit := execution.1.1.2.2.1 .writeBytes
  have cap : 8 * activeReads (hintWork ctx w) ≤ ctx.limits.writeBytes := exactWords.trans_le limit
  have within : activeReads (hintWork ctx w) ≤ ctx.limits.writeBytes / 8 := by omega
  have paid : ctx.limits.writeBytes ≤ 2^24 := preset.2.2.2.1
  refine ⟨?_,hh,?_,hw,rows.charges.width,by omega,rows.charges.within,within⟩
  · simpa only [readWork,CumulativeInstallation.readSource,CumulativeInstallation.sourceRows,List.length_map] using rows.charges.height
  · intro r member active
    obtain ⟨row,found,rfl⟩ := List.mem_map.mp member
    exact rows.charges.amounts row found active

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
