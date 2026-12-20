module

public import SP1Clean.Export.MixedPhysicalMemoryBalance
public import SP1Clean.Proofs.Completeness.MixedHaltPadding
import ToClean.Air.MessageFilter
import SP1Clean.Proofs.Completeness.MixedFinalChangeLedger
import SP1Clean.Export.WritePointSourceCapacity
import ToClean.Air.Footprint
import SP1Clean.Proofs.Completeness.MixedMemoryHandoffLedger

/-! # SP1Memory funding at both sparse boundaries

Each distinct used word opens at local time zero and closes against its exact terminal
record. Extra requested words cancel at those endpoints. The legacy checkpoint table
can contribute six disabled interactions and keeps its physical count.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.MixedPhysicalMemory
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary WriteProbe.AccessInventory OrdinaryMemoryTransfers

private theorem checkpoint_row (env : Environment SP1Field) (checked : HaltPaddingChip.component.operations.ConstraintsHold env)
    (i : Interaction SP1Field) (used : i ∈ HaltPaddingChip.component.operations.interactionValuesWith memoryChannel.toRaw env) : i.mult = 0 := by
  have zero := (HaltPaddingChip.constraints env).mp checked |>.2
  change (valueFromOffset HaltChip.Inputs 0 env).is_real = 0 at zero
  rw [← eval_varFromOffset_valueFromOffset] at zero
  have gate : Expression.eval env (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs SP1Field).is_real = 0 := by
    simpa only [circuit_norm] using zero
  rw [Operations.interactionValuesWith,HaltPaddingChip.interactions,Component.interactionsWith_eq] at used
  change i ∈ (((HaltChip.main (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs SP1Field)).operations
    (size HaltChip.Inputs)).interactionsWith memoryChannel.toRaw).map (AbstractInteraction.eval env) at used
  rw [HaltChip.interactionsWith_memory_eq] at used
  simp only [HaltChip.exposedMemoryInteractions, List.map_cons, List.map_nil, Channel.eval_pushedIf, Channel.eval_pulledIf,
    List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa only [Channel.pulledIfValue, Channel.pushedIfValue, circuit_norm] using gate

/-- The actual checkpoint row has zero signed Memory at every message, and occupies at most six sites. -/
theorem checkpoint (s t : ExecutionSnapshot) (data : ProverData SP1Field) :
    let table := MixedHaltPadding.table s t data
    LogUpBalanced (table.interactionsWith memoryChannel.toRaw) ∧ (table.interactionsWith memoryChannel.toRaw).length ≤ 6 := by
  intro table
  have ok := MixedHaltPadding.checked s t data
  constructor
  · intro msg
    rw [← balanceOf_filter_nonzero]
    have none : ((table.interactionsWith memoryChannel.toRaw).filter (fun i => decide (i.mult ≠ 0))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i h
      change i ∈ table.table.flatMap _ at h
      obtain ⟨r,used,member⟩ := List.mem_flatMap.mp h
      simp [checkpoint_row _ (ok.1 r used) i member]
    rw [none]
    rfl
  · rw [Table.interactionsWith_length]
    have width : table.component.channelWidth memoryChannel.toRaw = 6 := by
      change (HaltPaddingChip.component.operations.interactionsWith memoryChannel.toRaw).length = _
      rw [HaltPaddingChip.interactions,Component.interactionsWith_eq]
      change (((HaltChip.main (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs SP1Field)).operations (size HaltChip.Inputs)).interactionsWith memoryChannel.toRaw).length = _
      rw [HaltChip.interactionsWith_memory_eq]
      rfl
    rw [width, ok.2.2]
    split <;> decide

private theorem regroup (a b c d : SP1Field) : a + b + (c + d) = (a + c) + (b + d) := by ac_rfl

private theorem closed (a b c d : SP1Field) (h : a + c + (d + b) = 0) : a + b + (c + d) = 0 := by
  linear_combination h

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (keys : List ℕ) (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- The compiler's sparse incoming Memory table for either tagged bank. -/
@[expose] noncomputable def initial (ram : Bool) : Table SP1Field :=
  let s := source.sail.memorySnapshot
  let stream := MixedMemoryHistory.stream image source events rows
  initialTable s ram (terminals s stream keys data hint) data
    (terminal_count_fit ram s stream keys (MixedMemoryHistory.canonical run.1 routed) data hint)

/-- Physical contributors to the signed memory handoff, including the inactive checkpoint row. -/
@[expose] noncomputable def ledger : List (Interaction SP1Field) :=
  let init := initial run routed keys data hint
  let tables := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
  let pair (ram : Bool) := (init ram).interactionsWith memoryChannel.toRaw ++ (tables (.finalizer ram)).interactionsWith memoryChannel.toRaw
  (pair false ++ pair true) ++ ((MixedHaltPadding.table source target data).interactionsWith memoryChannel.toRaw ++
    interior.flatMap (fun id => (tables id).interactionsWith memoryChannel.toRaw))

private theorem complete {α : Type} (finals : List α) (select : α → Bool) (g f : α → Interaction SP1Field)
    (msg : Array SP1Field) (banks : Bool → List (Interaction SP1Field))
    (boundary : ∀ ram, balanceOf (banks ram) msg =
      balanceOf ((finals.filter (fun r => select r == ram)).map g) msg + balanceOf ((finals.filter (fun r => select r == ram)).map f) msg)
    (parts : ((finals.filter (fun r => select r == false)) ++ finals.filter (fun r => select r == true)).Perm finals)
    (legacy inside : List (Interaction SP1Field)) (p q : SP1Field) (inactive : balanceOf legacy msg = 0)
    (inner : balanceOf inside msg = p + q) (full : balanceOf (finals.map g) msg + p + (q + balanceOf (finals.map f) msg) = 0) :
    balanceOf ((banks false ++ banks true) ++ (legacy ++ inside)) msg = 0 := by
  have combine (emit : α → Interaction SP1Field) :
      balanceOf ((finals.filter (fun r => select r == false)).map emit) msg +
      balanceOf ((finals.filter (fun r => select r == true)).map emit) msg = balanceOf (finals.map emit) msg := by
    rw [← balanceOf_append, ← List.map_append]
    exact balanceOf_perm (parts.map emit)
  rw [balanceOf_append,balanceOf_append,boundary,boundary,balanceOf_append,inactive,zero_add,inner,
    regroup (balanceOf _ _) _ _ _, combine,combine]
  exact closed _ _ _ _ full

private theorem split_unit_bus {α β : Type} (roots : List α) (stream : List β)
    (beginning ending : α → MemoryMsg SP1Field) (new prior : β → MemoryMsg SP1Field)
    (funded : LogUpBalanced (((roots.map beginning ++ stream.map new).map memoryChannel.pushedValue) ++
      ((stream.map prior ++ roots.map ending).map memoryChannel.pulledValue))) (msg : Array SP1Field) :
    balanceOf (roots.map fun r => memoryChannel.pushedValue (beginning r)) msg + balanceOf ((stream.map new).map memoryChannel.pushedValue) msg +
      (balanceOf ((stream.map prior).map memoryChannel.pulledValue) msg + balanceOf (roots.map fun r => memoryChannel.pulledValue (ending r)) msg) = 0 := by
  simpa only [List.map_append, balanceOf_append, List.map_map, Function.comp_def] using funded msg

/-- Full signed physical balance for every genuine mixed execution, with arbitrary supplementary source keys. -/
theorem balanced : LogUpBalanced (ledger run routed keys data hint) := by
  intro msg
  let tape := MixedMemoryHistory.stream image source events rows
  let finals := (memoryFinalEntries tape).map (terminalOfEntry (p := SP1Prime))
  let s := source.sail.memorySnapshot
  let g := fun r : Terminal SP1Field => memoryChannel.pushedValue (genesis s r)
  let f := fun r : Terminal SP1Field => memoryChannel.pulledValue r.record
  let selected (ram : Bool) := finals.filter (fun r => r.ram == ram)
  have pair (ram : Bool) := sparse_memory_residual s tape keys (MixedMemoryHistory.addresses_in_layout run.1 routed) data hint ram msg
  let tables := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
  have residual (ram : Bool) : balanceOf ((initial run routed keys data hint ram).interactionsWith memoryChannel.toRaw ++
      (tables (.finalizer ram)).interactionsWith memoryChannel.toRaw) msg =
        balanceOf ((selected ram).map g) msg + balanceOf ((selected ram).map f) msg := by
    rw [← balanceOf_append]
    exact pair ram
  let p := balanceOf ((tape.map (message true)).map memoryChannel.pushedValue) msg
  let q := balanceOf ((tape.map (message false)).map memoryChannel.pulledValue) msg
  have full := split_unit_bus finals tape (genesis s) Terminal.record (message true) (message false)
    (MixedMemoryHistory.memory_balanced run.1 routed) msg
  exact complete finals Terminal.ram g f msg _ residual (MixedTargetMemory.terminal_kinds finals) _ _ p q
    ((checkpoint source target data).1 msg) (interior_balance run routed keys data hint msg) full

end SP1Clean.Export.MixedPhysicalMemory
