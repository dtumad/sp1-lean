import SP1Clean.Export.BoundaryPayloadSourceSlots
import ToClean.Air.AppendedAuthentication

/-! # Complete publisher inventory at the two fresh source channels

An original table with no added port cannot publish a payload receipt. Scanning
the actual physical registry therefore retains exactly the thirteen designated
source positions; their original order is fixed independently of all table contents.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

private theorem marked_length : (marked ctx).tables.length = 125 :=
  (preserved ctx).length.symm.trans (HintPeaks.table_count ctx)

attribute [local irreducible] HintPeaks.assembly publisher

private theorem untouched (w : EnsembleWitness (marked ctx)) (i : Fin 125)
    (absent : atPosition i.val = none) (ch : RawChannel F) (fresh : ch ∈ channels) :
    let t := w.tables[i.val]'(by rw [← w.same_length,marked_length]; exact i.isLt)
    ch ∉ t.component.circuit.channels := by
  intro t used
  have within : i.val < (marked ctx).tables.length := by rw [marked_length]; exact i.isLt
  have old : i.val < (prior ctx).tables.length := by rw [HintPeaks.table_count]; exact i.isLt
  have installed := w.same_circuits i.val within
  change ((prior ctx).tables.mapIdx (decorate ctx))[i.val] = t.component at installed
  have choose : ((prior ctx).tables.mapIdx (decorate ctx))[i.val] = (prior ctx).tables[i.val] := by
    exact (List.getElem_mapIdx (l := (prior ctx).tables) (f := decorate ctx) (i := i.val)).trans
      (by simp only [decorate,absent,Option.elim_none])
  rw [choose] at installed
  rw [← installed] at used
  exact old_separate ctx ch ((prior ctx).tables_channels _ (List.getElem_mem old) used) fresh

/-- Publisher enumeration in the installed physical order. -/
def physicalPublishers : List Publisher := (List.finRange 125).filterMap (fun i => atPosition i.val)

attribute [local irreducible] marked

/-- No table from the old verifier or its public interface can add another original receipt. -/
theorem published_ledger (w : EnsembleWitness (marked ctx)) (ch : RawChannel F) (fresh : ch ∈ channels) :
    w.interactionsWith ch = physicalPublishers.flatMap (fun f => ((markedSource ctx f).table w).interactionsWith ch) := by
  let old := (preserved ctx).transport w
  have absent : ch ∉ (prior ctx).channels := fun m => old_separate ctx ch m fresh
  have silent := old.interactionsWith_nil_of_not_registered ch absent
  change old.verifierInteractionsWith ch ++ _ = [] at silent
  have quiet := (List.append_eq_nil_iff.mp silent).1
  have data := (preserved ctx).data w
  have equal : old.verifierInteractionsWith ch = w.verifierInteractionsWith ch := by
    unfold EnsembleWitness.verifierInteractionsWith
    change (prior ctx).verifierOperations.interactionValuesWith ch old.data.publicEnvironment = _
    rw [show old.data = w.data from data]
    unfold Ensemble.verifierOperations
    rw [(preserved ctx).verifier]
  have length := w.same_length.symm.trans (marked_length ctx)
  let table (i : Fin 125) := w.tables[i.val]'(by rw [length]; exact i.isLt)
  have tables : (List.finRange 125).map table = w.tables := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_finRange,length]
    · intro i left right
      simp only [List.getElem_map,List.getElem_finRange,table,Fin.val_cast]
  change w.verifierInteractionsWith ch ++ w.tables.flatMap _ = _
  rw [← equal,quiet,List.nil_append,← tables,List.flatMap_map,physicalPublishers,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  cases found : atPosition i.val with
  | none => exact (table i).interactionsWith_nil_of_channel_not_mem (untouched ctx w i found ch fresh)
  | some f =>
    have atSite := position_of_atPosition found
    have here : (table i) = (markedSource ctx f).table w := by
      change w.tables[i.val] = w.tables[position f]
      exact getElem_congr_idx atSite.symm
    simp [here]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
