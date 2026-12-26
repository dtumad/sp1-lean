/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.ChannelChallenges
public import ToClean.Air.ChannelSource
public import ToClean.Air.PhysicalAssignment
import ToClean.Air.VerifierChannel

/-! # Reading a fixed-height Clean ensemble as a public channel registry

Every verifier or row site uses a registered channel. This gives the arity of
each site even on a malformed submission. The header is public and shares the
same assignment with every physical table and every challenge.
-/

@[expose] public section

namespace Clean.Air.Flat.EnsembleWiring
open Circuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

private theorem table_channel (ops : Operations F) (width h off : Nat) :
    ∀ i ∈ table ops width h off, i.channel ∈ ops.channels := by
  induction h generalizing off with
  | zero => simp [table]
  | succ h ih =>
    intro i mem
    rw [table] at mem
    rcases List.mem_append.mp mem with here | rest
    · obtain ⟨site, used, rfl⟩ := List.mem_map.mp here
      exact List.mem_map.mpr ⟨site, used, rfl⟩
    · exact ih _ _ rest

private theorem tables_channel (cs : List (Component F × Nat)) (off : Nat) :
    ∀ i ∈ tables off cs, ∃ c ∈ cs, i.channel ∈ c.1.operations.channels := by
  induction cs generalizing off with
  | nil => simp [tables]
  | cons a cs ih =>
    intro i mem
    rw [tables] at mem
    rcases List.mem_append.mp mem with here | rest
    · exact ⟨a, List.mem_cons_self, table_channel _ _ _ _ _ here⟩
    · obtain ⟨c, reg, found⟩ := ih _ _ rest
      exact ⟨c, List.mem_cons_of_mem _ reg, found⟩

variable (ens : Ensemble F P) (hs : Vector Nat ens.tables.length)

/-- Each row component and the verifier declare every channel they can emit. -/
theorem ledger_channel (i : AbstractInteraction F) (mem : i ∈ ledger ens hs) :
    i.channel ∈ ens.channels := by
  rcases List.mem_append.mp mem with front | rest
  · obtain ⟨site, used, rfl⟩ := List.mem_map.mp front
    exact ens.verifierOperations_channels_subset (List.mem_map.mpr ⟨site, used, rfl⟩)
  · obtain ⟨c, reg, found⟩ := tables_channel _ _ _ rest
    apply ens.tables_channels c.1 (List.of_mem_zip reg).1
    apply c.1.circuit.channels_subset c.1.rowInputVar c.1.rowOffset
    unfold Operations.channels at found
    rw [Component.interactions_eq] at found
    exact found

/-- A name selects one arity because registered names are distinct. -/
theorem channel_shape (ch : {c // c ∈ ens.channels}) :
    ∀ i ∈ (ledger ens hs).filter (fun i => i.channel.name == ch.val.name),
      i.channel.arity = ch.val.arity := by
  intro i mem
  obtain ⟨used, same⟩ := List.mem_filter.mp mem
  exact congrArg RawChannel.arity (List.inj_on_of_nodup_map ens.unique_channel_names
    (ledger_channel ens hs i used) ch.property (beq_iff_eq.mp same))

/-- One signed ledger per registered channel, including the public verifier. -/
def channelSource (header : P F) :
    ChannelSource F {c // c ∈ ens.channels} (List (List (Array F))) (challengeWidth ens) where
  arity c := c.val.arity
  capacity c := ((ledger ens hs).filter (·.channel.name == c.val.name)).length
  position c := ⟨challengeIndex ens c, Fin.castLE_injective _⟩
  prepare arrays :=
    let cells := pack header arrays
    let sites := ledger ens hs
    Thunk.pure fun c => ChannelWiring.inputValues
      (sites.filter (·.channel.name == c.val.name)) (channel_shape ens hs c) ⟨cells, rfl⟩

end Clean.Air.Flat.EnsembleWiring
