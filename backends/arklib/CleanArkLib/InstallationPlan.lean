/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.Installation
public import ToClean.Air.ChannelChallenges

/-! # Public channel capacities for a parameterized table installation

A binding may change the coefficients of gates and interactions. Keeping
the ordered channel names of each component and verifier fixes the number
of response positions without evaluating any of those coefficients. The
channel supplied by an external demand is checked even if the ordinary
registry has no entry for it.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Slots.Installation
open Circuit Air.Flat Air.Flat.SlotEnsemble

variable {F : Type} [FiniteField F]

/-- Check the prefix masks and row gates and all fixed columns except those whose
positions are assigned separate checks. Every replacement must still pass. -/
def checkRows (s : Installation F) (cells : Array F) (positions : List Nat) : Bool :=
  let env := Environment.fromArray cells (.empty F)
  (s.layout.mapIdx fun i b =>
    b.checkRows env (s.row i b.component).constraints &&
      (positions.contains i || b.fixed.all fun e => env e == 0)).all id

private theorem all_mapIdx_iff {α : Type*} (xs : List α) (test : Nat → α → Bool) :
    (xs.mapIdx test).all id = true ↔ ∀ i x, xs[i]? = some x → test i x = true := by
  simp only [List.all_eq_true, List.mem_mapIdx, id_eq, List.getElem?_eq_some_iff, forall_exists_index]
  constructor
  · rintro h i x hi rfl
    exact h _ i hi rfl
  · rintro h y i hi rfl
    exact h i _ hi rfl

/-- A fixed column can be omitted only when a matching check is present. Multiple
checks may cover the same position and the left conjunct retains all of them. -/
theorem rows_iff (s : Installation F) (cells : Array F) (checks : List FixedCheck) :
    s.rows cells checks ↔ (∀ check ∈ checks, check.valid) ∧
      s.checkRows cells (checks.flatMap (·.positions)) = true := by
  rw [rows, checkRows, all_mapIdx_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.all_eq_true, beq_iff_eq, ← gated_iff_checkRows, Equations.gated, and_assoc]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun b => imp_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have clean : (∀ check ∈ checks, i ∉ check.positions) ↔ i ∉ checks.flatMap (·.positions) := by
    simp
  rw [clean, value_eq, imp_iff_not_or, not_not]

/-- The ordinary verifier owns the header. One designated channel reads
a separate fixed collection of ports on a disjoint field vector. -/
structure Plan (F : Type) [FiniteField F] where
  reference : Installation F
  headerSize : Nat
  ch : RawChannel F
  ports : List (AbstractInteraction F)

/-- Instantiate the equation lists once per table. Reuse them across the
channel registry without expanding expressions for each physical row. -/
def equations (s : Installation F) : List (Block F × Equations F) :=
  s.layout.mapIdx fun i b => (b, s.row i b.component)

namespace Plan
variable (p : Plan F)

/-- Check the external demand exactly once, in place of the ordinary verifier
traffic on that channel. Matching is by the same name as in `channelsHold`. -/
def channels : List (RawChannel F) :=
  p.ch :: p.reference.channels.filter (fun k => k.name != p.ch.name)

/-- A channel and a proof it is installed. -/
abbrev Index := {k // k ∈ p.channels}

/-- Executable enumeration in installation order. -/
def enumerate : {ids : List p.Index // ∀ i : p.Index, i ∈ ids} :=
  ⟨p.channels.attach, List.mem_attach _⟩

/-- A public challenge coordinate for the pole and each message entry. -/
def dimension := channelListMaximum p.channels (fun k => k.arity + 1)

/-- Share a single vector across all channels. -/
def position (i : p.Index) : Fin (i.val.arity + 1) ↪ Fin p.dimension :=
  ⟨Fin.castLE (le_channelListMaximum p.channels (fun k => k.arity + 1) i), Fin.castLE_injective _⟩

/-- Count physical positions by multiplying the per-row site count by the installed
capacity. This includes vacant rows and interactions with signed weight zero. -/
def countSites (front : List (AbstractInteraction F)) (tables : List (Block F × Equations F))
    (k : RawChannel F) : Nat :=
  let publicPorts := if k.name = p.ch.name then p.ports else front
  publicPorts.countP (·.channel.name == k.name) +
    (tables.map fun t => t.1.capacity * t.2.interactions.countP (·.channel.name == k.name)).sum

/-- Read the widths of the whole registry from one installation. -/
def capacityAt (s : Installation F) : RawChannel F → Nat :=
  p.countSites s.verifier s.equations

/-- Number of positions fixed before receiving a message. -/
def capacity : RawChannel F → Nat := p.capacityAt p.reference

/-- Coefficient substitution may change the messages and weights, while leaving
the public capacities unchanged. No equality of channel predicates is required. -/
theorem capacityAt_eq (s : Installation F) (layout : s.layout = p.reference.layout)
    (rows : ∀ i a, (s.row i a).interactions.map (·.channel.name) =
      (p.reference.row i a).interactions.map (·.channel.name))
    (verifier : s.verifier.map (·.channel.name) = p.reference.verifier.map (·.channel.name))
    (k : RawChannel F) :
    p.capacityAt s k = p.capacity k := by
  have count {xs ys : List (AbstractInteraction F)} (same : xs.map (·.channel.name) = ys.map (·.channel.name)) :
      xs.countP (·.channel.name == k.name) = ys.countP (·.channel.name == k.name) := by
    simpa only [List.countP_map, Function.comp_def] using congrArg (List.countP (· == k.name)) same
  simp only [capacity, capacityAt, countSites, equations, layout, List.mapIdx_eq_zipIdx_map,
    List.map_map, Function.comp_def, count (rows _ _)]
  split <;> simp only [count verifier]

end Plan
end CleanArkLib.TableSystem.Slots.Installation
