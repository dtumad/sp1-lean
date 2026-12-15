module

public import CleanArkLib.Slots

/-! # Replacing the verifier's demand on a registered channel

A public vector of ports can encode a variable number of demands. Replacing
the original verifier calls preserves two independent tests. The natural number
of occurrences determines the field guard, and the signed message totals
determine the formal polynomial identity. All table sites stay in place.
-/

@[expose] public section

namespace CleanArkLib.TableSystem.Slots
open Air.Flat Air.Flat.SlotEnsemble Circuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]
variable (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : RawChannel F)

/-- Occurrences contributed by occupied physical rows, even at zero weight. -/
def tableCount (cells : Array F) : Nat :=
  (List.zipWith (fun c h => h * c.operations.interactions.countP (·.channel.name == ch.name))
    ens.tables (heights ens caps cells)).sum

/-- The original verifier contribution evaluated on the same header as the tables. -/
def verifierValues (cells : Array F) : List (Interaction F) :=
  let env := Environment.fromArray cells (.empty F)
  let xs := ChannelWiring.row ens.verifierOperations (varFromOffset (fields (size P)) 0)
  (xs.map (AbstractInteraction.eval env)).filter (·.channel.name == ch.name)

/-- A demand substitution must certify both natural counts and field-valued totals. -/
structure Replaces (ports : List (AbstractInteraction F)) (count : Nat) (cells : Array F) : Prop where
  /-- Every replacement port belongs to this channel. -/
  typed : ∀ i ∈ ports, i.channel = ch
  /-- The number of demanded interactions has not changed. -/
  occurrences : count = (verifierValues ens ch cells).length
  /-- Each message has the original signed multiplicity. -/
  totals : ∀ key, balanceOf (ports.map (AbstractInteraction.eval (.fromArray cells (.empty F)))) key =
    balanceOf (verifierValues ens ch cells) key

variable [ComputableRingChar F]

/-- A single channel with its demand supplied by symbolic public wires. -/
def WithDemand (ports : List (AbstractInteraction F)) (count : Nat) (cells : Array F) : Prop :=
  (_root_.Balance.logUp (F := F)).fits (count + tableCount ens caps ch cells) ∧
    Balance ch (ports ++ (blocks ens caps).flatMap Block.ledger) cells

/-- No validity hypothesis about the tables is needed. In particular, this
replacement cannot conceal an unbalanced producer or a wrapped site count. -/
theorem withDemand_iff {n : Nat} (cells : Vector F n) {ports : List (AbstractInteraction F)} {count : Nat}
    (registered : ch ∈ ens.channels) (same : Replaces ens ch ports count cells.toArray) :
    WithDemand ens caps ch ports count cells.toArray ↔
      (_root_.Balance.logUp (F := F)).fits (ens.interactionCount ch.name (heights ens caps cells.toArray)) = true ∧
      Balance ch (ledger ens caps) cells.toArray := by
  have occ : count = ens.verifierOperations.interactions.countP (·.channel.name == ch.name) := by
    rw [same.occurrences, verifierValues, ← List.countP_eq_length_filter]
    simp only [ChannelWiring.row, List.countP_map, Function.comp_def, AbstractInteraction.eval_channel,
      ChannelWiring.onCells]
  have shape := channel_shape ens caps ch registered
  have shape' : ∀ i ∈ (ports ++ (blocks ens caps).flatMap Block.ledger).filter
      (fun i => i.channel.name == ch.name), i.channel.arity = ch.arity := by
    intro i hi
    obtain ⟨mem, name⟩ := List.mem_filter.mp hi
    rcases List.mem_append.mp mem with hp | ht
    · rw [same.typed i hp]
    · exact shape _ (List.mem_filter.mpr ⟨List.mem_append_right _ ht, name⟩)
  have selected : ((ports.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))).filter
      fun i => i.channel.name == ch.name) = ports.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F))) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    simp only [AbstractInteraction.eval_channel, same.typed a ha, beq_self_eq_true]
  rw [WithDemand, balance_iff, balance_iff, ChannelWiring.forChannel?_iff, ChannelWiring.forChannel?_iff,
    and_iff_right shape', and_iff_right shape, occ]
  apply and_congr Iff.rfl
  simp only [LogUpBalanced, ledger, List.map_append, List.filter_append, balanceOf_append,
    selected, same.totals, verifierValues]


/-- Retain the local tests and each channel other than the replaced one. -/
def Remaining (pub : P F) (cells : Vector F (width ens caps)) : Prop :=
  Local ens caps pub cells ∧ ∀ k ∈ ens.channels, k ≠ ch →
    (_root_.Balance.logUp (F := F)).fits (ens.interactionCount k.name (heights ens caps cells.toArray)) = true ∧
    Balance k (ledger ens caps) cells.toArray

/-- A single substitution preserves the complete table system in both directions. -/
theorem replace_iff (pub : P F) (cells : Vector F (width ens caps))
    {ports : List (AbstractInteraction F)} {count : Nat}
    (registered : ch ∈ ens.channels) (same : Replaces ens ch ports count cells.toArray) :
    Remaining ens caps ch pub cells ∧ WithDemand ens caps ch ports count cells.toArray ↔
      (system ens).satisfies caps pub () cells := by
  change _ ↔ Satisfies ens caps pub cells
  rw [withDemand_iff ens caps ch cells registered same, Remaining, Satisfies, Ensemble.interactionsFit, List.all_eq_true]
  constructor
  · rintro ⟨⟨gates, rest⟩, checked⟩
    refine ⟨gates, ?_, ?_⟩
    · intro k mem
      by_cases eq : k = ch
      · exact eq.symm ▸ checked.1
      · exact (rest k mem eq).1
    · intro k mem
      by_cases eq : k = ch
      · exact eq.symm ▸ checked.2
      · exact (rest k mem eq).2
  · rintro ⟨gates, fits, balanced⟩
    exact ⟨⟨gates, fun k mem _ => ⟨fits k mem, balanced k mem⟩⟩, fits ch registered, balanced ch registered⟩

end CleanArkLib.TableSystem.Slots
