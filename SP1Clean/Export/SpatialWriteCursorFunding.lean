module

public import SP1Clean.Export.SpatialObserverFunding
import SP1Clean.Export.WriteObserverSlotLedger
import SP1Clean.Proofs.Completeness.WriteCursorLedger

/-! # Funding the installed chronological output cursor

The original verifier starts the cursor. Slot eight of the observer advances it at
every WRITE, and slot fourteen closes it against the four outgoing stream lengths.
The spatial replacement and the resource counters preserve the complete ledger.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard WriteEffects WriteEffects.Witness
open WriteObservationAssembly WriteSourceRegistry

private theorem cursor_endpoints {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (WriteObservationAssembly.assembly image source target final)) :
    (w.interactionsWith WriteEffects.cursorChannel.toRaw).Perm (cursorChannel.pushedValue (initialCursor source.clock) :: (observed w).interactionsWith WriteEffects.cursorChannel.toRaw) := by
  have registered : WriteEffects.cursorChannel.toRaw ∈ WriteObservationAssembly.channels := List.mem_of_getElem? (i := 11) rfl
  have pub := public_endpoint_perm w WriteEffects.cursorChannel.toRaw (protocol_installed image source target final _ registered)
  simpa [Channel.pushedValue,Channel.pulledValue,closeChannel,cursorChannel,WriteEffects.cursorChannel.toRaw,Channel.toRaw] using pub

private theorem public_cursor_start {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (preprocessing image source target final)) :
    ((withPublicChecks w).interactionsWith WriteEffects.cursorChannel.toRaw).Perm (cursorChannel.pushedValue (initialCursor source.clock) :: w.interactionsWith WriteEffects.cursorChannel.toRaw) :=
  cursor_endpoints (image := image) (source := source) (target := target) (final := final) (withPublicChecks w)

attribute [local irreducible] WriteSourceRegistry.base WriteObservationAssembly.preprocessing WriteObservationAssembly.build in
private theorem cursor_slots {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (base image source target final)) {suffix : List (Table SP1Field)}
    (registry : suffix.map Table.component = tables source target) {left right : Table SP1Field}
    (dispatch : suffix[8]? = some left) (close : suffix[14]? = some right) :
    ((withPublicChecks (build w suffix registry)).interactionsWith WriteEffects.cursorChannel.toRaw).Perm
      (([cursorChannel.pushedValue (initialCursor source.clock)] ++ left.interactionsWith WriteEffects.cursorChannel.toRaw) ++ right.interactionsWith WriteEffects.cursorChannel.toRaw) := by
  let pre := build w suffix registry
  have registered : WriteEffects.cursorChannel.toRaw ∈ WriteObservationAssembly.channels := List.mem_of_getElem? (i := 11) rfl
  have parts := fresh_slots_ledger pre WriteEffects.cursorChannel.toRaw registered (ne_of_apply_ne RawChannel.name (by decide))
  have uses : selectedSlots source target WriteEffects.cursorChannel.toRaw = [8,14] := rfl
  simp only [uses,List.flatMap_cons,List.flatMap_nil,List.append_nil] at parts
  have leftEq := build_slot_ledger w suffix registry 8 left dispatch WriteEffects.cursorChannel.toRaw
  have rightEq := build_slot_ledger w suffix registry 14 right close WriteEffects.cursorChannel.toRaw
  have pair := parts.trans (congrArg₂ List.append leftEq rightEq)
  exact (public_cursor_start pre).trans (List.Perm.of_eq (congrArg (_ :: ·) pair))

private theorem observer_cursor {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {readers : WriteAllocation.Readers} {entries : List Entry} (collected : native? image source events readers = some entries)
    (data : ProverData SP1Field) (fit) {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (base image source target final)) {suffix : List (Table SP1Field)}
    (registry : suffix.map Table.component = tables source target)
    (dispatch : suffix[8]? = some (dispatchTable (inputs entries).dispatches data fit))
    (close : suffix[14]? = some (closeTable source target events data)) :
    CheckedLedger ((withPublicChecks (build w suffix registry)).interactionsWith WriteEffects.cursorChannel.toRaw)
      (2 + 2 * WitnessGeneration.demandHeight (events.countP WriteObservations.isWriteCall)) := by
  have result := compiled_cursor run collected data fit
  exact CheckedLedger.of_perm (CheckedLedger.of_size_lt result.1 (result.1 ▸ result.2.1) result.2.2)
    (cursor_slots w registry dispatch close)

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

/-- The complete chronological cursor ledger on the compiler witness uses two sites per
padded dispatch row and two boundary sites. Every message cancels. -/
theorem compiled_writeCursor {readers : WriteAllocation.Readers} (collected : native? ctx.image ctx.source events readers = some entries)
    (fit) (dispatch : suffix[8]? = some (dispatchTable (inputs entries).dispatches data fit))
    (close : suffix[14]? = some (closeTable ctx.source ctx.target events data))
    (block added : List (Table SP1Field)) (roles extraRows) :
    let run := execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := accountReads event
    CheckedLedger (full.interactionsWith WriteEffects.cursorChannel.toRaw) (2 + 2 * WitnessGeneration.demandHeight (events.countP WriteObservations.isWriteCall)) := by
  intro run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let original := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  have seen : WriteEffects.cursorChannel.toRaw ∈ (observer ctx).channels := List.mem_of_getElem? (i := 11) rfl
  have kept := (writePositions_retained ctx).1.compiler_ledger routed data hint packets execution bounds prepared seen
    (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide)) block added roles extraRows
  rw [show full.interactionsWith WriteEffects.cursorChannel.toRaw = _ from kept.1]
  exact observer_cursor run.1 collected data fit original prepared.registered dispatch close

end SP1Clean.Export.NativeShard.SpatialReads
