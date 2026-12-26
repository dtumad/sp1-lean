/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.InstallationLedger
public import ToClean.Air.ChannelSource

/-! # Public ledgers for parameterized installations

Take the channel widths and capacities from the reference installation. The local
test counts the actual occupied rows in natural numbers, checks arities of every
declared site that has at least one physical slot, and charges the verifier or the
external demand as appropriate. The scan then reads each channel independently.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Slots.Installation
open Circuit Air.Flat Air.Flat.SlotEnsemble LogUpCircuit

variable {F : Type} [FiniteField F]

/-- Cache the capacity, actual height and per-row sites before traversing the channels.
Only mask fields are needed to determine the height. -/
def inventory (s : Installation F) (cells : Array F) :
    List (Nat × Nat × List (AbstractInteraction F)) :=
  let env := Environment.fromArray cells (.empty F)
  s.layout.mapIdx fun i b =>
    (b.capacity, Gadgets.PrefixMask.length (b.flags env), (s.row i b.component).interactions)

private theorem inventory_count (s : Installation F) (cells : Array F) (name : String) :
    ((s.inventory cells).map fun item =>
      item.2.1 * item.2.2.countP (·.channel.name == name)).sum = s.count name cells := by
  let env := Environment.fromArray cells (.empty F)
  have heights :
      (s.layout.map fun b => TableSlots.height (eval env b.input)) =
        s.layout.zipIdx.map fun x => Gadgets.PrefixMask.length (eval env x.1.input.1) := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 s.layout]
    simp only [List.map_map, Function.comp_def, TableSlots.height, Gadgets.PrefixMask.length, circuit_norm]
  unfold count
  rw [heights]
  simp only [env, inventory, Block.flags_eq, List.mapIdx_eq_zipIdx_map, List.map_map,
    Function.comp_def, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]

/-- Check arity by the same name used to select a channel in the verifier. -/
def checkWidths (k : RawChannel F) (xs : List (AbstractInteraction F)) : Bool :=
  xs.all fun i => i.channel.name != k.name || i.channel.arity == k.arity

omit [FiniteField F] in
private theorem checkWidths_iff (k : RawChannel F) (xs : List (AbstractInteraction F)) :
    checkWidths k xs = true ↔
      ∀ i ∈ xs.filter (fun i => i.channel.name == k.name), i.channel.arity = k.arity := by
  simp [checkWidths, or_iff_not_imp_left]

private theorem block_arity (e : Equations F) (b : Block F) (env : Environment F) (k : RawChannel F) :
    (∀ r ∈ blockValues e b env k.name, r.channel.arity = k.arity) ↔
      (b.capacity = 0 ∨ checkWidths k e.interactions = true) := by
  have length : b.slots.length = b.capacity := by simp [Block.slots]
  rw [blockValues_eq, checkWidths_iff]
  simp only [Equations.ledger, List.map_flatMap, List.filter_flatMap,
    List.map_map, List.filter_map, Function.comp_def, AbstractInteraction.eval_channel,
    AbstractInteraction.guard, ChannelWiring.onCells, List.forall_mem_flatMap, List.forall_mem_map]
  by_cases h : b.capacity = 0
  · simp [List.length_eq_zero_iff.mp (length.trans h), h]
  · obtain ⟨slot, mem⟩ := List.exists_mem_of_ne_nil b.slots
      (fun e => h (length.symm.trans (congrArg List.length e)))
    exact ⟨fun all => Or.inr (all slot mem), fun checked _ _ => checked.resolve_left h⟩

namespace Plan
variable (p : Plan F) (s : Installation F) {m n : Nat} (x : Vector F m) (cells : Vector F n)

/-- Collect the whole installation's public capacities without reinstantiating
the row equations at each name. -/
def capacities : List (RawChannel F × Nat) :=
  let tables := p.reference.equations
  p.channels.map fun k => (k, p.countSites p.reference.verifier tables k)

theorem capacities_eq : p.capacities = p.channels.map (fun k => (k, p.capacity k)) := rfl

/-- An executable degree bound for the complete public installation. -/
def degreeBound : Nat :=
  let tables := p.reference.equations
  channelListMaximum p.channels fun k => p.countSites p.reference.verifier tables k - 1

theorem degree_le (i : p.Index) : p.capacity i.val - 1 ≤ p.degreeBound :=
  le_channelListMaximum p.channels (fun k => p.capacity k - 1) i

private theorem widths_iff (k : RawChannel F) :
    (checkWidths k (if k.name = p.ch.name then p.ports else s.verifier) = true ∧
      ((s.inventory cells.toArray).all fun item =>
        item.1 == 0 || checkWidths k item.2.2) = true) ↔
        ∀ r ∈ p.ledger s x cells k, r.channel.arity = k.arity := by
  rw [ledger, collect, List.forall_mem_append]
  refine and_congr ((checkWidths_iff ..).trans ?_) ?_
  · simp only [List.forall_mem_map, AbstractInteraction.eval_channel]
  · simp only [inventory, equations, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.forall_mem_flatten, List.mapIdx_eq_zipIdx_map, List.forall_mem_map, block_arity]

/-- Malformed submissions still have a fixed-size representation. The shape
test is enforced separately on exactly the same cells. -/
def packOrZero (k : RawChannel F) (n : Nat) (ledger : List (Interaction F)) : Input k.arity n F :=
  match pack? k n ledger with
  | some data => data
  | none => (Vector.replicate n (Vector.replicate _ 0), Vector.replicate n 0)

/-- The read is total on arbitrary submissions. `read_packed` proves that a successful
local check always supplies the original physical ledger with its signed weights. -/
def read (i : p.Index) : Input i.val.arity (p.capacity i.val) F :=
  packOrZero i.val (p.capacity i.val) (p.ledger s x cells i.val)

/-- A binding and both field vectors are projections of one committed message.
Challenge coefficients may be shared with additional channels. -/
def source {M : Type*} {d : Nat} (bind : M → Installation F) (externalCells : M → Vector F m)
    (tableCells : M → Vector F n) (pos : (i : p.Index) → Fin (i.val.arity + 1) ↪ Fin d) :
    ChannelSource F p.Index M d :=
  let publicSites := p.reference.equations
  { arity i := i.val.arity
    capacity i := p.countSites p.reference.verifier publicSites i.val
    position := pos
    prepare a :=
      let installed := bind a
      let sites := installed.equations
      let x := externalCells a
      let cells := tableCells a
      Thunk.pure fun i => packOrZero i.val (p.countSites p.reference.verifier publicSites i.val)
        (p.collect x cells installed.verifier sites i.val) }

/-- Sharing the row equations does not change a single occurrence. -/
theorem source_read {M : Type*} {d : Nat} (bind : M → Installation F) (externalCells : M → Vector F m)
    (tableCells : M → Vector F n) (pos : (i : p.Index) → Fin (i.val.arity + 1) ↪ Fin d)
    (i : p.Index) (a : M) :
    (p.source bind externalCells tableCells pos).read i a = p.read (bind a) (externalCells a) (tableCells a) i :=
  rfl

private theorem balance_values (k : RawChannel F) (xs : List (AbstractInteraction F))
    {n : Nat} (cells : Vector F n) (ys : List (Interaction F))
    (eq : ys = (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))).filter
      (·.channel.name == k.name)) :
    Balance k xs cells.toArray ↔
      (∀ y ∈ ys, y.channel.arity = k.arity) ∧ LogUpBalanced ys := by
  rw [balance_iff, ChannelWiring.forChannel?_iff, eq]
  simp only [List.filter_map, Function.comp_def, List.forall_mem_map, AbstractInteraction.eval_channel]

variable [ComputableRingChar F]

/-- Count occupied physical occurrences independently of the signed multiplicities.
Check the shape of the installed expressions before reading any channel messages. -/
def checkChannels (occurrences : Nat) (cells : Array F) : Bool :=
  let data := s.inventory cells
  p.channels.all fun k =>
    let count := if k.name = p.ch.name then occurrences else s.verifier.countP (·.channel.name == k.name)
    let rows := (data.map fun item => item.2.1 * item.2.2.countP (·.channel.name == k.name)).sum
    (Clean.Balance.logUp (F := F)).fits (count + rows) &&
      (checkWidths k (if k.name = p.ch.name then p.ports else s.verifier) &&
        data.all fun item => item.1 == 0 || checkWidths k item.2.2)

theorem checkChannels_iff (occurrences : Nat) :
    p.checkChannels s occurrences cells.toArray = true ↔
      ∀ k ∈ p.channels,
        let count := if k.name = p.ch.name then occurrences else s.verifier.countP (·.channel.name == k.name)
        (Clean.Balance.logUp (F := F)).fits (count + s.count k.name cells.toArray) = true ∧
          ∀ r ∈ p.ledger s x cells k, r.channel.arity = k.arity := by
  simp only [checkChannels, List.all_eq_true, Bool.and_eq_true, inventory_count]
  apply forall₂_congr
  intro k _
  rw [← widths_iff]
  simp only [List.all_eq_true]

/-- This opening supplies all occurrences of this channel, including its zero-weight sites. -/
theorem read_packed (occurrences : Nat) (capacities : ∀ k, p.capacityAt s k = p.capacity k)
    (checked : p.checkChannels s occurrences cells.toArray = true) (i : p.Index) :
    pack? i.val (p.capacity i.val) (p.ledger s x cells i.val) = some (p.read s x cells i) := by
  have widths := ((p.checkChannels_iff s x cells occurrences).mp checked i.val i.property).2
  have room := (p.ledger_length s x cells i.val).trans (capacities i.val)
  obtain ⟨v, packed⟩ := Option.isSome_iff_exists.mp (pack?_isSome i.val _ _ room.le
    (fun r mem => r.same_size.trans (widths r mem)))
  simp only [read, packOrZero, packed]

private def Good (occurrences : Nat) (k : RawChannel F) : Prop :=
  let count := if k.name = p.ch.name then occurrences else s.verifier.countP (·.channel.name == k.name)
  (Clean.Balance.logUp (F := F)).fits (count + s.count k.name cells.toArray) = true ∧
    (∀ r ∈ p.ledger s x cells k, r.channel.arity = k.arity) ∧ LogUpBalanced (p.ledger s x cells k)

private theorem all_good (occurrences : Nat) (registry : s.channels = p.reference.channels) :
    s.channelsHold p.headerSize p.ch cells.toArray ∧ s.external p.ch p.ports occurrences x cells ↔
      ∀ k ∈ p.channels, p.Good s x cells occurrences k := by
  have ordinary : s.channelsHold p.headerSize p.ch cells.toArray ↔
      ∀ k ∈ s.channels, k.name ≠ p.ch.name → p.Good s x cells occurrences k := by
    refine forall₂_congr fun k _ => imp_congr_right fun ne => ?_
    dsimp only [Good]
    rw [ite_eq_right ne]
    exact and_congr Iff.rfl (balance_values k _ cells _ (p.ledger_ordinary s x cells k ne))
  have demand : s.external p.ch p.ports occurrences x cells ↔ p.Good s x cells occurrences p.ch := by
    dsimp only [Good]
    rw [ite_eq_left rfl]
    exact and_congr Iff.rfl (balance_values p.ch _
      (toElements (M := ProvablePair (fields m) (fields n)) (x, cells)) _ (p.ledger_external s x cells))
  rw [ordinary, demand, registry, and_comm]
  simp only [channels, List.forall_mem_cons, List.mem_filter, bne_iff_ne, and_imp]

/-- A parameterized installation checks one fixed set of channels. The field bounds are
on occupied occurrences, whereas the ledger counts every physical slot. -/
theorem channels_iff (occurrences : Nat) (registry : s.channels = p.reference.channels)
    (capacities : ∀ k, p.capacityAt s k = p.capacity k) :
    s.channelsHold p.headerSize p.ch cells.toArray ∧ s.external p.ch p.ports occurrences x cells ↔
      p.checkChannels s occurrences cells.toArray = true ∧ ∀ i, Balanced (p.read s x cells i) := by
  rw [all_good p s x cells occurrences registry]
  constructor
  · intro all
    have checked := (p.checkChannels_iff s x cells occurrences).mpr
      (fun k mem => ⟨(all k mem).1, (all k mem).2.1⟩)
    exact ⟨checked, fun i => (pack?_balanced (p.read_packed s x cells occurrences capacities checked i)).mpr
      (all _ i.property).2.2⟩
  · rintro ⟨checked, balanced⟩ k mem
    have ok := (p.checkChannels_iff s x cells occurrences).mp checked k mem
    exact ⟨ok.1, ok.2, (pack?_balanced (p.read_packed s x cells occurrences capacities checked ⟨k, mem⟩)).mp
      (balanced ⟨k, mem⟩)⟩

/-- For an arbitrary opening, the exact installed relation is the conjunction
of the replacement checks, executable local checks and the weighted ledgers.
Both sides inspect the same cells and the same external opening. -/
theorem holds_iff (checks : List FixedCheck) (occurrences : Nat) (x : Vector F m)
    (cells : Vector F n) (registry : s.channels = p.reference.channels)
    (capacities : ∀ k, p.capacityAt s k = p.capacity k) :
    s.Holds p.headerSize p.ch checks p.ports occurrences x cells ↔
      (∀ check ∈ checks, check.valid) ∧
      s.checkRows cells.toArray (checks.flatMap (·.positions)) = true ∧
      p.checkChannels s occurrences cells.toArray = true ∧
      ∀ i : p.Index, Balanced (p.read s x cells i) := by
  rw [Holds, rows_iff, and_assoc, channels_iff p s x cells occurrences registry capacities]

end Plan
end CleanArkLib.TableSystem.Slots.Installation
