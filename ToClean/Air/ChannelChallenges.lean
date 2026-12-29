module

public import ToClean.Air.EnsembleWiring

/-! # One public challenge vector for a registry of channels

Clean counts physical interactions per channel. This module identifies those counts
with the lengths of the fixed wiring, before any messages or weights are evaluated.
A shared challenge has enough coordinates for every registered channel.
-/

@[expose] public section

namespace Clean.Air.Flat
variable {F : Type}

/-- Maximum of a public per-channel parameter, including an empty registry. -/
def channelListMaximum (channels : List (RawChannel F)) (f : RawChannel F → Nat) :=
  (0 :: channels.map f).max (by simp)

theorem le_channelListMaximum (channels : List (RawChannel F)) (f : RawChannel F → Nat)
    (ch : {c // c ∈ channels}) : f ch.val ≤ channelListMaximum channels f :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 (List.mem_map_of_mem ch.property))

variable [FiniteField F] {P : TypeMap} [ProvableType P]

/-- All channel counts at the given heights, in registry order. Prepare the
verifier and each row's interactions once for the whole registry. -/
def Ensemble.interactionCounts (ens : Ensemble F P) (heights : List ℕ) :
    List (RawChannel F × ℕ) :=
  let verifier := ens.verifierOperations.interactions
  let rows := List.zipWith (fun c h => (h, c.operations.interactions)) ens.tables heights
  ens.channels.map fun ch =>
    let matchesName := fun i : AbstractInteraction F => i.channel.name == ch.name
    (ch, verifier.countP matchesName + (rows.map fun r => r.1 * r.2.countP matchesName).sum)

/-- Batching preserves the single-channel count even on a truncated height list. -/
theorem Ensemble.interactionCounts_eq (ens : Ensemble F P) (heights : List ℕ) :
    ens.interactionCounts heights = ens.channels.map fun ch => (ch, ens.interactionCount ch.name heights) := by
  simp only [interactionCounts, interactionCount, List.map_zipWith]

/-- The batched bounds test is exactly Clean's capacity check. -/
theorem Ensemble.interactionCounts_fit (ens : Ensemble F P) (heights : List ℕ) (balance : Balance F) :
    (ens.interactionCounts heights).all (fun c => balance.fits c.2) = ens.interactionsFit balance heights := by
  rw [interactionCounts_eq, List.all_map]
  rfl

/-- Maximum over a flat ensemble's registered channels. -/
def channelMaximum (ens : Ensemble F P) (f : RawChannel F → Nat) :=
  channelListMaximum ens.channels f

theorem le_channelMaximum (ens : Ensemble F P) (f : RawChannel F → Nat) (ch : {c // c ∈ ens.channels}) :
    f ch.val ≤ channelMaximum ens f :=
  le_channelListMaximum ens.channels f ch

/-- One public challenge vector supplies a prefix of coefficients to each channel. -/
abbrev challengeWidth (ens : Ensemble F P) := channelMaximum ens (fun c => c.arity + 1)

/-- Include a channel coefficient in the verifier’s common challenge vector. -/
def challengeIndex (ens : Ensemble F P) (ch : {c // c ∈ ens.channels}) :
    Fin (ch.val.arity + 1) → Fin (challengeWidth ens) :=
  Fin.castLE (le_channelMaximum ens (fun c => c.arity + 1) ch)

namespace EnsembleWiring

private theorem count_table (ops : Operations F) (width h off : Nat) (name : String) :
    (table ops width h off).countP (·.channel.name == name) =
      h * ops.interactions.countP (·.channel.name == name) := by
  induction h generalizing off with
  | zero => simp [table]
  | succ h ih =>
    rw [table, List.countP_append, ih, Nat.succ_mul, Nat.add_comm]
    simp [ChannelWiring.row, List.countP_map, Function.comp_def, ChannelWiring.onCells]

private theorem count_tables (cs : List (Component F)) (hs : List Nat) (off : Nat) (name : String) :
    (tables off (cs.zip hs)).countP (·.channel.name == name) =
      (List.zipWith (fun c h => h * c.operations.interactions.countP (·.channel.name == name)) cs hs).sum := by
  induction cs generalizing hs off with
  | nil => simp [tables]
  | cons c cs ih =>
    cases hs with
    | nil => simp [tables]
    | cons h hs =>
      simp only [List.zip_cons_cons, tables, List.countP_append, count_table, ih, List.zipWith_cons_cons,
        List.sum_cons]

/-- The degree budget can be computed by Clean's public interaction count.
The identity counts repeated messages and disabled interactions. -/
theorem ledger_count (ens : Ensemble F P) (hs : Vector Nat ens.tables.length) (name : String) :
    ((ledger ens hs).filter (·.channel.name == name)).length = ens.interactionCount name hs.toList := by
  rw [← List.countP_eq_length_filter, ledger, List.countP_append, count_tables]
  simp [Ensemble.interactionCount, ChannelWiring.row, List.countP_map, Function.comp_def,
    ChannelWiring.onCells]

end EnsembleWiring
end Clean.Air.Flat
