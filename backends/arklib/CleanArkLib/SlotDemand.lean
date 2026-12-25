module

public import CleanArkLib.Slots

/-! # Replacing the verifier's demand on a registered channel

A fixed vector of opening fields can encode a variable number of demands.
Clean rebinds the replacement ports and the table ledger to disjoint ranges
of one assignment before forming the channel polynomial. The actual demand
count and occupied table heights determine the field guard. Every signed
message total must match the original verifier ledger.
-/

@[expose] public section

open Clean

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

variable {m n : Nat}

/-- A demand substitution certifies both the natural count and field-valued totals.
The new ports read the opening, while the original verifier reads the table header. -/
structure ReplacesFrom (ports : List (AbstractInteraction F)) (count : Nat)
    (x : Vector F m) (cells : Vector F n) : Prop where
  /-- Every replacement port belongs to this channel. -/
  typed : ∀ i ∈ ports, i.channel = ch
  /-- A disabled opening slot need not contribute an occurrence. -/
  occurrences : count = (verifierValues ens ch cells.toArray).length
  /-- Each message has the original signed multiplicity. -/
  totals : ∀ key, balanceOf (ports.map (AbstractInteraction.eval (.fromArray x.toArray (.empty F)))) key =
    balanceOf (verifierValues ens ch cells.toArray) key

/-- Wire the opening ports to the first `m` fields and the existing physical
ledger to the next `n`. The layout is independent of all field assignments. -/
def externalLedger (m n : Nat) (ports : List (AbstractInteraction F)) : List (AbstractInteraction F) :=
  let wires := varFromOffset (F := F) (ProvablePair (fields m) (fields n)) 0
  ports.map (ChannelWiring.onCells wires.1) ++
    ((blocks ens caps).flatMap Block.ledger).map (ChannelWiring.onCells wires.2)

/-- Evaluating the combined ledger reads the two original ranges independently.
Even an out-of-range variable of one source cannot read cells of the other. -/
theorem eval_ranges (ports sites : List (AbstractInteraction F)) (x : Vector F m) (cells : Vector F n) :
    let wires := varFromOffset (F := F) (ProvablePair (fields m) (fields n)) 0
    (ports.map (ChannelWiring.onCells wires.1) ++ sites.map (ChannelWiring.onCells wires.2)).map
      (AbstractInteraction.eval (.fromInput (Input := ProvablePair (fields m) (fields n)) (x, cells) (.empty F))) =
    ports.map (AbstractInteraction.eval (.fromArray x.toArray (.empty F))) ++
      sites.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F))) := by
  let wires := varFromOffset (F := F) (ProvablePair (fields m) (fields n)) 0
  let env := Environment.fromInput (Input := ProvablePair (fields m) (fields n)) (x, cells) (.empty F)
  have split : eval env wires = (x, cells) :=
    ProvableType.Clean.eval_fromInput_varFromOffset_zero (Input := ProvablePair (fields m) (fields n)) (x, cells) _
  rw [CircuitType.eval_var_provablePair] at split
  obtain ⟨left, right⟩ := Prod.mk.inj split
  dsimp only [env, wires] at left right
  simp only [List.map_append, List.map_map, Function.comp_def,
    ChannelWiring.eval_onCells _ _ (.empty F), left, right]

/-- Separate the external ports and the physical ensemble sites on the same input. -/
theorem eval_externalLedger (ports : List (AbstractInteraction F)) (x : Vector F m) (cells : Vector F n) :
    (externalLedger ens caps m n ports).map
      (AbstractInteraction.eval (.fromInput (Input := ProvablePair (fields m) (fields n)) (x, cells) (.empty F))) =
    ports.map (AbstractInteraction.eval (.fromArray x.toArray (.empty F))) ++
      ((blocks ens caps).flatMap Block.ledger).map
        (AbstractInteraction.eval (.fromArray cells.toArray (.empty F))) :=
  eval_ranges ports _ x cells

private theorem external_shape (ports : List (AbstractInteraction F))
    (registered : ch ∈ ens.channels) (typed : ∀ i ∈ ports, i.channel = ch) :
    ∀ i ∈ (externalLedger ens caps m n ports).filter (fun i => i.channel.name == ch.name),
      i.channel.arity = ch.arity := by
  intro i hi
  obtain ⟨mem, name⟩ := List.mem_filter.mp hi
  rcases List.mem_append.mp mem with port | table
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp port
    exact congrArg RawChannel.arity (typed p hp)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp table
    exact channel_shape ens caps ch registered t (List.mem_filter.mpr ⟨List.mem_append_right _ ht, name⟩)

variable [ComputableRingChar F]

/-- One exact channel polynomial on the concatenation of the opening and table
fields. The natural occurrence guard charges the declared demand count and
all sites on occupied rows, including those with vanishing multiplicity. -/
def WithExternalDemand (ports : List (AbstractInteraction F)) (count : Nat)
    (x : Vector F m) (cells : Vector F n) : Prop :=
  (Clean.Balance.logUp (F := F)).fits (count + tableCount ens caps ch cells.toArray) ∧
    Balance ch (externalLedger ens caps m n ports)
      (toElements (M := ProvablePair (fields m) (fields n)) (x, cells)).toArray

/-- No validity hypothesis about the tables is needed. In particular, the substitution
cannot conceal an unbalanced producer or a wrapped site count. -/
theorem withExternalDemand_iff (x : Vector F m) (cells : Vector F n)
    {ports : List (AbstractInteraction F)} {count : Nat}
    (registered : ch ∈ ens.channels) (same : ReplacesFrom ens ch ports count x cells) :
    WithExternalDemand ens caps ch ports count x cells ↔
      (Clean.Balance.logUp (F := F)).fits (ens.interactionCount ch.name (heights ens caps cells.toArray)) = true ∧
      Balance ch (ledger ens caps) cells.toArray := by
  have occ : count = ens.verifierOperations.interactions.countP (·.channel.name == ch.name) := by
    rw [same.occurrences, verifierValues, ← List.countP_eq_length_filter]
    simp only [ChannelWiring.row, List.countP_map, Function.comp_def, AbstractInteraction.eval_channel,
      ChannelWiring.onCells]
  have selected : ((ports.map (AbstractInteraction.eval (.fromArray x.toArray (.empty F)))).filter
      fun i => i.channel.name == ch.name) = ports.map (AbstractInteraction.eval (.fromArray x.toArray (.empty F))) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    simp only [AbstractInteraction.eval_channel, same.typed a ha, beq_self_eq_true]
  rw [WithExternalDemand, balance_iff, balance_iff, ChannelWiring.forChannel?_iff, ChannelWiring.forChannel?_iff,
    and_iff_right (external_shape ens caps ch ports registered same.typed),
    and_iff_right (channel_shape ens caps ch registered), occ]
  apply and_congr Iff.rfl
  rw [eval_externalLedger]
  simp only [LogUpBalanced, ledger, List.map_append, List.filter_append, balanceOf_append,
    selected, same.totals, verifierValues]

/-- Retain the local tests and each channel other than the replaced one. -/
def Remaining (pub : P F) (cells : Vector F (width ens caps)) (fixed : Prop) : Prop :=
  LocalWith ens caps pub cells fixed ∧ ∀ k ∈ ens.channels, k ≠ ch →
    (Clean.Balance.logUp (F := F)).fits (ens.interactionCount k.name (heights ens caps cells.toArray)) = true ∧
    Balance k (ledger ens caps) cells.toArray

/-- A demand substitution can share its opening with the local fixed-column checks.
Both substitutions must preserve the same physical assignment. -/
theorem replace_external_iff (pub : P F) (x : Vector F m) (cells : Vector F (width ens caps))
    {ports : List (AbstractInteraction F)} {count : Nat}
    {fixed : Prop} (preserves : LocalWith ens caps pub cells fixed ↔ Local ens caps pub cells)
    (registered : ch ∈ ens.channels) (same : ReplacesFrom ens ch ports count x cells) :
    Remaining ens caps ch pub cells fixed ∧ WithExternalDemand ens caps ch ports count x cells ↔
      (system ens).satisfies caps pub () cells := by
  change _ ↔ Satisfies ens caps pub cells
  rw [withExternalDemand_iff ens caps ch x cells registered same, Remaining, preserves, Satisfies,
    Ensemble.interactionsFit, List.all_eq_true]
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
