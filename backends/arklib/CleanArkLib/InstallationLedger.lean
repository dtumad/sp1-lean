/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.InstallationPlan

/-! # Read a channel on a physical opening

Select the requested ports before the row scan. Evaluate each interaction in
its own zero-extended environment, scaling only its multiplicity by occupancy.
The result is exactly the corresponding subsequence of the installed equations,
including repeated messages, vacant rows and any malformed mask values.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Slots.Installation
open Circuit Air.Flat Air.Flat.SlotEnsemble

variable {F : Type} [FiniteField F]

/-- Evaluate just the selected ports in this block, without creating new expression trees. -/
def blockValues (e : Equations F) (b : Block F) (env : Environment F) (name : String) :
    List (Interaction F) :=
  let uses := e.interactions.filter (·.channel.name == name)
  if uses.isEmpty then [] else
    (b.slotValues env).flatMap fun slot =>
      let row := Environment.fromArray slot.2.toArray (.empty F)
      uses.map fun i =>
        let r := i.eval row
        { r with mult := slot.1 * r.mult }

/-- Filtering commutes with installing and evaluating all the gated interactions. -/
theorem blockValues_eq (e : Equations F) (b : Block F) (env : Environment F) (name : String) :
    blockValues e b env name =
      ((e.ledger b).map (AbstractInteraction.eval env)).filter (·.channel.name == name) := by
  simp only [blockValues, Block.slotValues_eq, List.flatMap_map, Equations.ledger,
    List.map_flatMap, List.filter_flatMap,
    List.map_map, List.filter_map, Function.comp_def, AbstractInteraction.eval_guard,
    ChannelWiring.eval_onCells _ _ (.empty F), AbstractInteraction.eval_channel]
  split
  next empty => simp [List.isEmpty_iff.mp empty]
  next => rfl

private theorem blockValues_length (e : Equations F) (b : Block F) (env : Environment F) (name : String) :
    (blockValues e b env name).length =
      b.capacity * e.interactions.countP (·.channel.name == name) := by
  rw [blockValues_eq, ← List.countP_eq_length_filter]
  simp [Equations.ledger, List.countP_flatMap, List.countP_map, Block.slots, List.map_const',
    Function.comp_def, AbstractInteraction.eval_channel, AbstractInteraction.guard, ChannelWiring.onCells]

namespace Plan
variable (p : Plan F) (s : Installation F) {m n : Nat} (x : Vector F m) (cells : Vector F n)

/-- Read the entire physical ledger of one named channel. The prefix comes from
the external demand or the verifier, followed by all installed table occurrences. -/
def collect (verifier : List (AbstractInteraction F)) (tables : List (Block F × Equations F))
    (k : RawChannel F) : List (Interaction F) :=
  let env := Environment.fromArray cells.toArray (.empty F)
  let front := if k.name = p.ch.name then p.ports else verifier
  let input := if k.name = p.ch.name then x.toArray else
    (eval env (varFromOffset (F := F) (fields p.headerSize) 0)).toArray
  ((front.filter (·.channel.name == k.name)).map (AbstractInteraction.eval (.fromArray input (.empty F)))) ++
    (tables.map fun t => blockValues t.2 t.1 env k.name).flatten

/-- All channels are read from the same instantiated row equations. -/
def ledger : RawChannel F → List (Interaction F) :=
  p.collect x cells s.verifier s.equations

/-- No filtering on the activity bit or multiplicity occurs. -/
theorem ledger_length (k : RawChannel F) :
    (p.ledger s x cells k).length = p.capacityAt s k := by
  simp only [ledger, collect, capacityAt, countSites, List.length_append, List.length_map,
    ← List.countP_eq_length_filter, List.length_flatten, List.map_map, Function.comp_def, blockValues_length]

private theorem tableValues_eq (env : Environment F) (name : String) :
    (s.equations.map fun t => blockValues t.2 t.1 env name).flatten =
      (s.sites.map (AbstractInteraction.eval env)).filter (·.channel.name == name) := by
  simp only [sites, equations, List.map_flatten, List.filter_flatten, List.mapIdx_eq_zipIdx_map,
    List.map_map, Function.comp_def, blockValues_eq]

/-- The verifier contributes only its installed header interactions on this name. -/
theorem ledger_ordinary (k : RawChannel F) (ordinary : k.name ≠ p.ch.name) :
    p.ledger s x cells k =
      let header := varFromOffset (F := F) (fields p.headerSize) 0
      let xs := s.verifier.map (ChannelWiring.onCells header) ++ s.sites
      (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))).filter
        (·.channel.name == k.name) := by
  simp only [ledger, collect, ite_eq_right ordinary, tableValues_eq, List.map_append, List.filter_append,
    List.map_map, List.filter_map, Function.comp_def, ChannelWiring.eval_onCells _ _ (.empty F),
    AbstractInteraction.eval_channel]

/-- The external demand is evaluated on its own disjoint range. -/
theorem ledger_external :
    p.ledger s x cells p.ch =
      let wires := varFromOffset (F := F) (ProvablePair (fields m) (fields n)) 0
      let xs := p.ports.map (ChannelWiring.onCells wires.1) ++ s.sites.map (ChannelWiring.onCells wires.2)
      (xs.map (AbstractInteraction.eval
        (.fromInput (Input := ProvablePair (fields m) (fields n)) (x, cells) (.empty F)))).filter
        (·.channel.name == p.ch.name) := by
  simp only [ledger, collect, ↓reduceIte, tableValues_eq, eval_ranges, List.filter_append,
    List.filter_map, Function.comp_def, AbstractInteraction.eval_channel]

end Plan
end CleanArkLib.TableSystem.Slots.Installation
