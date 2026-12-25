module

public import SP1Clean.Export.WriteObservationBuild
public import SP1Clean.Export.WriteObservationHandoff
import ToClean.Air.TableLedgerSlices

/-! # Physical channel occurrences at each canonically installed observer slot -/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
attribute [local irreducible] base withSources preprocessing

/-- An observer table retains its entire ordered channel ledger after Clean installs the
extended table set and public input. Its physical slot supplies the identity proof. -/
theorem build_slot_ledger (w : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registry : suffix.map Table.component = tables source target) (i : Fin 19) (t : Table SP1Field)
    (atSuffix : suffix[i.val]? = some t) (ch : RawChannel SP1Field) :
    ((slot image source target final i).table (build w suffix registry)).interactionsWith ch = t.interactionsWith ch := by
  let selected := slot image source target final i
  have position : selected.index.val = ((installSources w).tables.map (·.interactionsWith ch)).length + i.val := by
    rw [List.length_map, ← (installSources w).same_length]
    rfl
  have ledgers := (appended image source target final).extend_tableLedgers (installSources w) suffix registry ch
  have physical := congrArg (fun ls : List (List (Interaction SP1Field)) => ls[selected.index.val]?) ledgers
  rw [List.getElem?_map, selected.table_lookup, Option.map_some, position,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, atSuffix, Option.map_some] at physical
  exact Option.some.inj physical

/-- A channel registered on exactly two observer components has the complete original
ledgers of those two tables in order, including the effects of both public verifiers. -/
theorem build_pair_ledger (w : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registry : suffix.map Table.component = tables source target) (ch : RawChannel SP1Field) (fresh : ch ∈ channels)
    (privateChannel : ch ≠ WriteProbe.readbackChannel.toRaw)
    (publicSilent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.closeChannel (p := SP1Prime)).name])
    (i j : Fin 19) (selected : selectedSlots source target ch = [i,j]) (left right : Table SP1Field)
    (first : suffix[i.val]? = some left) (second : suffix[j.val]? = some right) :
    (withPublicChecks (build w suffix registry)).interactionsWith ch = left.interactionsWith ch ++ right.interactionsWith ch := by
  rw [withPublicChecks_ledger _ _ (protocol_installed _ _ _ _ ch fresh) publicSilent,
    fresh_slots_ledger _ ch fresh privateChannel,selected]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [build_slot_ledger w suffix registry i left first ch,build_slot_ledger w suffix registry j right second ch]

end SP1Clean.Export.WriteObservationAssembly
