import CleanArkLib.Slots
import SP1Clean.Export.BootEditWitness
import SP1Clean.Export.BootSlotStreams
import SP1Clean.Export.BootStreamCells
import SP1Clean.Export.BootBlockCells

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

/-- Physical position of the eight-byte stream blocks. -/
def blockPosition : Nat := 110

/-- The stream keys and all byte lanes are recovered in the original order. -/
def Blocks (c : BootClaim) (caps : Vector Nat 130)
    (x : Advice cap c.publicInputs.replies.length F) (cells : Array F) : Prop :=
  let ctx := context c [] (c.boot [])
  Slots.Provider (blocks (assembly ctx) (capacities ctx caps)) blockPosition cells (BootBlockCells.Installed c x)

theorem blocks_match (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events)
    (x : Advice cap c.publicInputs.replies.length F) (cells : SlotInput ctx caps F)
    (valid : Advice.Valid x) (small : BootStreamRows.publicCost c cap < 2^48) (limit : caps[110] ≤ 2^27)
    (same : WriteStreams.fromEndpoints ctx.source.host ctx.target.host =
      BootStreamRows.streams c (Advice.endpoint c x)) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray blockPosition
      (Blocks c caps x cells.toArray) := by
  have found := SlotCapacity.blocksAt ctx
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  obtain ⟨b, hit, component⟩ := Option.map_eq_some_iff.mp found
  have bound : b.capacity ≤ 2^27 := by
    have n := congrArg (fun ns => ns[110]?) (blocks_capacities (assembly ctx) (capacities ctx caps))
    simp only [List.getElem?_map, hit, Option.map_some] at n
    have eq : b.capacity = caps[110] := by simpa [capacities] using n
    exact eq.trans_le limit
  unfold Blocks
  refine Slots.matches_provider _ _ _ _ _ _
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events) b hit ?_
  intro mask
  dsimp only
  simp only [component]
  rw [b.rows_eq_opened _ mask]
  exact BootBlockCells.installed_iff _ _ _ mask valid small bound _ _ same

/-- Select the public substitution from the declared capacity, independently of private usage. -/
def checks (c : BootClaim) (caps : Vector Nat 130)
    (x : Advice cap c.publicInputs.replies.length F) (cells : Array F) : List Slots.FixedCheck :=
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
