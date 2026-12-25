module

public import SP1Clean.Export.MutableHintFunding
import SP1Clean.Export.WriteAllocationQueue
public import SP1Clean.Export.InstalledImmutableLedger
import Mathlib.Tactic.IntervalCases

/-! # Mutable queue funding transported to the complete observer witness

The original three handler arrays, singleton closing seal and guarded allocator are taken
at their actual registry slots. Both verifier endpoints remain in the same signed ledger.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics HintQueue Soundness Machine TraceGen FormalModel.Shard HostHintQueue
open WriteSourceRegistry WriteMixedSourceTables WriteAllocation WriteEffects.Witness
attribute [local irreducible] withSources preprocessing

private theorem last_two {α : Type*} (xs : List α) (h : 21 ≤ xs.length) :
    (xs.take 21).drop 19 = [xs[19],xs[20]] := by
  apply List.ext_getElem
  · simp [List.length_drop,List.length_take,Nat.min_eq_left h]
  · intro i hi bound
    have small : i < 2 := by simpa only [List.length_cons,List.length_nil] using bound
    interval_cases i <;> simp

private theorem handler_slice {α : Type*} (xs : List α) (h : xs.length = 35) :
    (xs.take 21)[0]'(by simp [h]) :: (xs.take 21).drop 19 = [xs[0],xs[19],xs[20]] := by
  rw [List.getElem_take,last_two xs (by omega)]

private theorem original_handler_queue {image : ProgramImage} {source target : ExecutionSnapshot} {final : State SP1Field}
    (w : EnsembleWitness (preprocessing image source target final)) :
    let ch := (stateChannel (p := SP1Prime)).toRaw
    (physicalHintHandlerRows w).flatMap hintQueueValues =
      (hintHostTable w 0).interactionsWith ch ++
        ((hintHostTable w 19).interactionsWith ch ++ (hintHostTable w 20).interactionsWith ch) := by
  let orig : EnsembleWitness (HostObserved.ensemble image source target final) := supervisor w
  let host := hostWitness orig
  let xs := HostLocalCore.auxiliaryTables host
  have count : xs.length = 35 := by
    have all := congrArg List.length (HostLocalCore.auxiliaryTables_components host)
    rw [List.length_map] at all
    exact all
  have fixed : HostHintReadLocal.queueTables host = [hintHostTable w 0,hintHostTable w 19,hintHostTable w 20] :=
    handler_slice xs count
  have same := HostQueueOrder.interactions (HostHintReadLocal.queueTables host) (HostHintReadLocal.queueTables_aligned host)
  change _ = (physicalHintHandlerRows w).flatMap hintQueueValues at same
  rw [← same,fixed]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

attribute [local irreducible] base ofExecution

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
  {rows : List MixedCompiledRow}
  (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
  (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet) (header : SP1PublicIO SP1Field)

/-- All original physical occurrences fund the mutable state channel, independently of the
remaining provider tables. Their exact arrays are installed before final data is derived. -/
theorem installed_mutable_queue (remaining : WriteMixedControlTables.Remaining ctx.image ctx.source ctx.target ctx.rebasedHintQueue)
    (suffix : List (Table SP1Field)) (reg : suffix.map Table.component = tables ctx.source ctx.target)
    (readers : Readers) {entries : List Entry} (collected : native? ctx.image ctx.source events readers = some entries)
    (openFit)
    (opening : suffix[15]? = some (openTable (inputs entries).openings data openFit))
    (sealed : suffix[11]? = some (HostHintSnapshot.Seal.tableFor ctx.target.host.io.hints (outgoingState (ctx := ctx) run.1) data)) :
    let fixed := WriteMixedControlTables.install run routed data remaining
    let host := WriteMixedFixedResources.install run routed data hint packets fixed
    let prior := WriteMixedHostTables.install run.1 data host
    let w := ofExecution run routed ctx.rebasedHintQueue data hint header prior packets
    CheckedLedger ((withPublicChecks (build w suffix reg)).interactionsWith (stateChannel (p := SP1Prime)).toRaw)
      (mutableQueueSites (ctx := ctx) run.1 data entries) := by
  intro fixed host prior w
  let pre := build w suffix reg
  let ch := (stateChannel (p := SP1Prime)).toRaw
  have head := built_hint_host_ledger suffix reg w 0 (HintHandlers.readTable run.1 data) rfl
    (WriteMixedControlTables.original_arrays run routed data hint packets header remaining .hintRead) ch
  have nonempty := built_hint_host_ledger suffix reg w 19 (HintHandlers.lengthTable run.1 false data) rfl
    (WriteMixedControlTables.original_arrays run routed data hint packets header remaining (.hintLength false)) ch
  have empty := built_hint_host_ledger suffix reg w 20 (HintHandlers.lengthTable run.1 true data) rfl
    (WriteMixedControlTables.original_arrays run routed data hint packets header remaining (.hintLength true)) ch
  let terminal := slot ctx.image ctx.source ctx.target ctx.rebasedHintQueue 11
  have present : ch ∈ (preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
    apply (preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables_channels _ (terminal.component_eq ▸ List.getElem_mem terminal.index.isLt)
    exact List.mem_of_getElem? (i := 0) rfl
  rw [withPublicChecks_ledger pre ch present (of_decide_eq_true rfl)]
  apply CheckedLedger.of_perm (mutableQueue_funded (ctx := ctx) run.1 data readers collected openFit)
  have complete := allocation_queue_ledger pre
  dsimp only at complete
  rw [original_handler_queue,head,nonempty,empty,build_slot_ledger w suffix reg 11 _ sealed ch,
    build_slot_ledger w suffix reg 15 _ opening ch] at complete
  exact complete

end SP1Clean.Export.WriteObservationAssembly
