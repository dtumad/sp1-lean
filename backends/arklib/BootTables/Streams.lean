module

public import BootTables.Provider
public import SP1Clean.Export.BootEditWitness
import SP1Clean.Export.BootSlotStreams
public import SP1Clean.Export.BootStreamCells
public import SP1Clean.Export.BootBlockCells

/-! # WRITE metadata at fixed public offsets

A public count of possible metadata entries suffices. The same reply
prefix and output masks used by the host opening govern the fixed cells.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Streams

open Air.Flat Circuit Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload SlotEnsemble CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

/-- Index of the stream metadata provider, before the outgoing hint walk. -/
@[expose] def position := 105

variable {cap : AdviceCapacity}

/-- Read only the public block and the submitted masks and counts. -/
@[expose] def Installed (c : BootClaim) (caps : Vector Nat 130)
    (x : Advice cap c.publicInputs.replies.length SP1Field) (cells : Array SP1Field) : Prop :=
  publicProvider c caps position cells (BootStreamCells.Installed c x)

/-- Entire metadata provider, including the last row at zero demand. -/
theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events)
    (x : Advice cap c.publicInputs.replies.length SP1Field) (cells : SlotInput ctx caps SP1Field)
    (valid : Advice.Valid x) (small : BootStreamRows.publicCost c cap < 2^48)
    (same : WriteStreams.fromEndpoints ctx.source.host ctx.target.host =
      BootStreamRows.streams c (Advice.endpoint c x)) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps x cells.toArray) := by
  unfold Installed
  refine provider_matches c caps ctx events cells position (by decide) _ (SlotCapacity.streamAt ctx) _ ?_
  intro width m input mask _
  exact BootStreamCells.installed_iff _ _ _ mask valid small _ _ same

/-- Physical position of the eight-byte stream blocks. -/
@[expose] def blockPosition : Nat := 110

/-- The stream keys and all byte lanes are recovered in the original order. -/
@[expose] def Blocks (c : BootClaim) (caps : Vector Nat 130)
    (x : Advice cap c.publicInputs.replies.length SP1Field) (cells : Array SP1Field) : Prop :=
  publicProvider c caps blockPosition cells (BootBlockCells.Installed c x)

theorem blocks_match (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events)
    (x : Advice cap c.publicInputs.replies.length SP1Field) (cells : SlotInput ctx caps SP1Field)
    (valid : Advice.Valid x) (small : BootStreamRows.publicCost c cap < 2^48) (limit : caps[110] ≤ 2^27)
    (same : WriteStreams.fromEndpoints ctx.source.host ctx.target.host =
      BootStreamRows.streams c (Advice.endpoint c x)) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray blockPosition
      (Blocks c caps x cells.toArray) := by
  unfold Blocks
  refine provider_matches c caps ctx events cells blockPosition (by decide) _ (SlotCapacity.blocksAt ctx) _ ?_
  intro width m input mask capEq
  have bound : m ≤ 2^27 := capEq.trans_le limit
  exact BootBlockCells.installed_iff _ _ _ mask valid small bound _ _ same

/-- Select the public substitution from the declared capacity, independently of private usage. -/
@[expose] def checks (c : BootClaim) (caps : Vector Nat 130)
    (x : Advice cap c.publicInputs.replies.length SP1Field) (cells : Array SP1Field) : List Slots.FixedCheck :=
  if BootStreamRows.publicCost c cap < 2^48 then
    ⟨[position], Installed c caps x cells⟩ ::
      if caps[110] ≤ 2^27 then [⟨[blockPosition], Blocks c caps x cells⟩] else []
  else []

theorem covers {c : BootClaim} {l : Layout} (w : EditWitness c l) (good : w.Controls) :
    let ctx := context c w.packed.hints w.packed.target
    ∀ check ∈ checks c l.tables w.advice w.packed.installed.toArray,
      Slots.MatchesGroup (assembly ctx) (capacities ctx l.tables) w.packed.installed.toArray check := by
  intro ctx check member
  unfold checks at member
  split at member
  next small =>
    have same := BootStreamRows.fromEndpoints c w.hints w.endpoint haltPc (endpointClock w.cells.toArray)
      (BootChangeCheck.entries w.edits)
    rcases List.mem_cons.mp member with rfl | rest
    · exact (Streams.matches c l.tables ctx rfl w.advice w.packed.installed good.2 small same).covers _ _
    split at rest
    next fit =>
      obtain rfl := List.mem_singleton.mp rest
      exact (blocks_match c l.tables ctx rfl w.advice w.packed.installed good.2 small fit same).covers _ _
    next => simp at rest
  next => simp at member

end SP1Clean.Export.BootTables.Streams
