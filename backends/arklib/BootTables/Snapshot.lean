module

public import BootTables.HintWords
public import SP1Clean.Export.BootSnapshotCells
import SP1Clean.Export.BootSlotStreams

/-! # The outgoing hint walk at public offset 108

The compacted shapes contain the ordinals, word position, flags, length
and word. Every other input remains on its submitted physical row. The
native component still enforces its count equation and its channel ledger.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Snapshot
open Air.Flat Circuit Gadgets Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

/-- Index in the 130-table assembly. -/
@[expose] def position : Nat := 108

variable {n : Nat}

/-- This provider depends only on the target tape, irrespective of how
many words were allocated, read, or already present at boot. -/
@[expose] def Installed (c : BootClaim) (caps : Vector Nat 130) (target : ByteChunks.Input n SP1Field)
    (cells : Array SP1Field) : Prop :=
  publicProvider c caps position cells (BootSnapshotCells.Installed HintWords.coordinate target)

theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (target : ByteChunks.Input n SP1Field) (cells : SlotInput ctx caps SP1Field)
    (small : n + caps[108] < SP1Prime) (room : ByteChunks.cost ctx.target.host.io.hints ≤ n)
    (pack : target = ByteChunks.pack n ctx.target.host.io.hints) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps target cells.toArray) := by
  unfold Installed
  refine provider_matches c caps ctx events cells position (by decide) _ (SlotCapacity.outgoingAt ctx) _ ?_
  intro width m input mask cap
  rw [HintWords.coordinate_eq, pack]
  exact BootSnapshotCells.installed_iff _ room (by rw [cap]; exact small) _ mask

/-- Include inactive slots on both sides of the auxiliary ledger. -/
@[expose] def checks (c : BootClaim) (caps : Vector Nat 130) (target : ByteChunks.Input n SP1Field) (cells : Array SP1Field) :
    List Slots.FixedCheck :=
  if n + caps[108] < SP1Prime then [⟨[position], Installed c caps target cells⟩] else []

theorem covers {c : BootClaim} {l : Layout} (w : EditWitness c l) (good : w.Controls) :
    let ctx := context c w.packed.hints w.packed.target
    ∀ check ∈ checks c l.tables w.advice.target w.packed.installed.toArray,
      Slots.MatchesGroup (assembly ctx) (capacities ctx l.tables) w.packed.installed.toArray check := by
  intro ctx check member
  unfold checks at member
  split at member
  next small =>
    obtain ⟨fit, eq⟩ := (Advice.valid_iff c w.advice).mp good.2
    have packed : w.advice.target = ByteChunks.pack l.advice.queue ctx.target.host.io.hints :=
      congrArg Advice.target eq
    obtain rfl := List.mem_singleton.mp member
    exact (Snapshot.matches c l.tables ctx rfl _ w.packed.installed small fit.2.1 packed).covers _ _
  next => simp at member

end SP1Clean.Export.BootTables.Snapshot
