import CleanArkLib.Slots
import SP1Clean.Export.BootEditWitness
import SP1Clean.Export.BootSlotStreams
import SP1Clean.Export.BootStreamCells

/-! # WRITE metadata at fixed public offsets

A public count of possible metadata entries suffices. The same reply
prefix and output masks used by the host opening govern the fixed cells.
-/

namespace SP1Clean.Export.BootTables.Streams

open Air.Flat Circuit Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload SlotEnsemble CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq
private abbrev F := ZMod SP1Prime

/-- Index of the stream metadata provider, before the outgoing hint walk. -/
def position := 105

variable {cap : AdviceCapacity}

/-- Read only the public block and the submitted masks and counts. -/
def Installed (c : BootClaim) (caps : Vector Nat 130)
    (x : Advice cap c.publicInputs.replies.length F) (cells : Array F) : Prop :=
  let ctx := context c [] (c.boot [])
  Slots.Provider (blocks (assembly ctx) (capacities ctx caps)) position cells (BootStreamCells.Installed c x)

/-- Entire metadata provider, including the last row at zero demand. -/
theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events)
    (x : Advice cap c.publicInputs.replies.length F) (cells : SlotInput ctx caps F)
    (valid : Advice.Valid x) (small : BootStreamRows.publicCost c cap < 2^48)
    (same : WriteStreams.fromEndpoints ctx.source.host ctx.target.host =
      BootStreamRows.streams c (Advice.endpoint c x)) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps x cells.toArray) := by
  have found := SlotCapacity.streamAt ctx
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  obtain ⟨b, hit, component⟩ := Option.map_eq_some_iff.mp found
  unfold Installed
  refine Slots.matches_provider _ _ _ _ _ _
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events) b hit ?_
  intro mask
  dsimp only
  simp only [component]
  rw [b.rows_eq_opened _ mask]
  exact BootStreamCells.installed_iff _ _ _ mask valid small _ _ same

/-- Select the public substitution from the declared capacity, independently of private usage. -/
def checks (c : BootClaim) (caps : Vector Nat 130)
    (x : Advice cap c.publicInputs.replies.length F) (cells : Array F) : List Slots.FixedCheck :=
  if BootStreamRows.publicCost c cap < 2^48 then [⟨[position], Installed c caps x cells⟩] else []

theorem covers {c : BootClaim} {l : Layout} (w : EditWitness c l) (good : w.Controls) :
    let ctx := context c w.packed.hints w.packed.target
    ∀ check ∈ checks c l.tables w.advice w.packed.installed.toArray,
      Slots.MatchesGroup (assembly ctx) (capacities ctx l.tables) w.packed.installed.toArray check := by
  intro ctx check member
  unfold checks at member
  split at member
  next small =>
    obtain rfl := List.mem_singleton.mp member
    exact (Streams.matches c l.tables ctx rfl w.advice w.packed.installed good.2 small
      (BootStreamRows.fromEndpoints c w.hints w.endpoint haltPc (endpointClock w.cells.toArray)
        (BootChangeCheck.entries w.edits))).covers _ _
  next => simp at member

end SP1Clean.Export.BootTables.Streams
