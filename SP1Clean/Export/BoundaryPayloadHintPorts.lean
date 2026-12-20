module

public import SP1Clean.Export.BoundaryPayloadSourceCells

/-! # Both physical HINT_READ ports on the common execution witness

The two source families retain their physical row order, activity and entire
RAM message throughout projection to the native CPU. This equality is about the
supplied arrays and applies to arbitrary witnesses.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness BoundaryPayload WriteObservationAssembly
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)

private def hintPair (row : HintReadCoverage.Row (p := SP1Prime)) : SP1Field × HostRamAccessChip.Message SP1Field :=
  (HintReadCoverage.rowActivity row, (HintReadCoverage.rowInput row).ram.message)

private theorem hint_projection (last : Bool) (env : Environment SP1Field) :
    let c := RamSources.original (.hint last)
    let proj := RamSources.projection (.hint last)
    (env (proj.gate c.rowInputVar c.rowOffset), eval env (proj.message c.rowInputVar c.rowOffset)) = hintPair (last,env) := by
  let input := varFromOffset (F := SP1Field) HintReadWordChip.RowInput 0
  change (env input.2, eval env input.1.ram.message) = (_, _)
  rw [← HintReadCoverage.eval_rowInput]
  simp only [HintReadCoverage.rowActivity,HostRamAccessChip.Inputs.message,HostRamAccessChip.Inputs.clockLow,
    circuit_norm,input]

private theorem hint_cells (last : Bool) (cells : Array SP1Field) (a b : ProverData SP1Field) :
    hintPair (last, Environment.fromArray cells a) = hintPair (last, Environment.fromArray cells b) := by
  have input := ProvableType.valueFromOffset_congr (F := SP1Field) HintReadWordChip.RowInput 0
    (env := Environment.fromArray cells a) (env' := Environment.fromArray cells b) (fun _ _ => rfl)
  exact Prod.ext rfl (congrArg (fun r : HintReadWordChip.RowInput SP1Field => r.1.ram.message) input)

private theorem hint_occurrences (w : EnsembleWitness (prior ctx)) (last : Bool) :
    let host := hostObserver ctx (HintPeaks.readWitness ctx w)
    let old := WriteSourceRegistry.raw (supervisor (observed host)) (.host (.word last))
    ramOccurrences ctx w (.hint last) = old.table.map (fun cells => hintPair (last,old.environment cells)) := by
  intro host old
  let t := (sourceSlot ctx (.inl (.hint last))).table w
  change (t.table.map _) = _
  rw [ram_source_cells ctx w (.hint last)]
  apply List.map_congr_left
  intro cells _
  exact (hint_projection last (t.environment cells)).trans (hint_cells last cells t.data old.data)

private theorem selected {A : Type} (xs : List A) (g : A → SP1Field × HostRamAccessChip.Message SP1Field) :
    ((xs.map g).filter fun r => r.1 = 1).map Prod.snd =
      (xs.filter fun x => (g x).1 = 1).map (fun x => (g x).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (g x).1 = 1 <;> simp [h,ih]

private theorem observed_words {image : ProgramImage} {source target : ExecutionSnapshot}
    (host : EnsembleWitness (native image source target)) :
    let old := supervisor (observed host)
    let rows := TransitionView.readIndexedRows HintReadCoverage.variants
      [WriteSourceRegistry.raw old (.host (.word false)),WriteSourceRegistry.raw old (.host (.word true))]
    ((rows.filter (fun x => (hintPair x).1 = 1)).map (fun x => (hintPair x).2)) =
      (cpuWords host).map fun r => (HintReadCoverage.rowInput r).ram.message := by
  intro old rows
  change _ = (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view
    (HostHintReadLocal.wordTables (WriteSourceRegistry.hostWitness old))).map _
  rw [WriteSourceRegistry.word_tables old,HintReadCoverage.active_rows]
  rfl

/-- The two gated-on publisher lists are exactly the original transfer records used
by the mixed CPU memory history, in physical order and with full multiplicity. -/
theorem hint_records (w : EnsembleWitness (prior ctx)) :
    let host := hostObserver ctx (HintPeaks.readWitness ctx w)
    (((ramOccurrences ctx w (.hint false) ++ ramOccurrences ctx w (.hint true)).filter fun r => r.1 = 1).map Prod.snd) =
      (cpuWords host).map fun r => (HintReadCoverage.rowInput r).ram.message := by
  intro host
  let old := supervisor (observed host)
  let original (last : Bool) := WriteSourceRegistry.raw old (.host (.word last))
  let rows := TransitionView.readIndexedRows HintReadCoverage.variants [original false,original true]
  have occurs : ramOccurrences ctx w (.hint false) ++ ramOccurrences ctx w (.hint true) = rows.map hintPair := by
    rw [hint_occurrences,hint_occurrences]
    simp only [rows,TransitionView.readIndexedRows,HintReadCoverage.variants,List.zip_cons_cons,List.zip_nil_left,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_map, Function.comp_def]
    rfl
  rw [occurs,selected]
  exact observed_words host

end SP1Clean.Export.NativeShard.SpatialReads.Payload
