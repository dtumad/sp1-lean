module

public import CleanArkLib.SlotDemand
public import CleanArkLib.Wiring

/-! # Sharing a physical installation between typed Clean ensembles

Only the equations and channel occurrences of a row are needed after
installation. A public reference layout supplies the offsets, masks and
unchanged fixed columns. A client can connect other equations and ports
at individual positions, or a shared opening across several positions.
The comparison is on the submitted fields, before taking any existential
over witnesses. In particular it preserves the natural occurrence bound.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Slots
open Air.Flat Air.Flat.SlotEnsemble Circuit Wiring

variable {F : Type} [FiniteField F]

/-- Clean's two arithmetic projections of a row, without its witness generator. -/
structure Equations (F : Type) where
  constraints : List (Expression F)
  interactions : List (AbstractInteraction F)

def Equations.ofComponent (c : Component F) : Equations F :=
  ⟨c.operations.constraints, c.operations.interactions⟩

/-- Keep the row-local binding separate from the coefficients supplied by the client. -/
def Equations.gated (e : Equations F) (b : Block F) (cells : Array F) : Prop :=
  ∀ i : Fin b.capacity, ∀ g ∈ e.constraints,
    value cells b.input.1[i] * value cells (RowConstraints.onRow b.input.2[i] g) = 0

def Equations.ledger (e : Equations F) (b : Block F) : List (AbstractInteraction F) :=
  b.slots.flatMap fun s =>
    (e.interactions.map (ChannelWiring.onCells s.2)).map (AbstractInteraction.guard s.1)

/-- The verifier ports are expressed on the header. Their row substitution
is performed by the installation, just like a native verifier. -/
structure Installation (F : Type) [FiniteField F] where
  layout : List (Block F)
  row : Nat → Component F → Equations F
  channels : List (RawChannel F)
  verifier : List (AbstractInteraction F)

namespace Installation

variable (s : Installation F)

def rows (cells : Array F) (checks : List FixedCheck) : Prop :=
  (∀ check ∈ checks, check.valid) ∧
  ∀ i b, s.layout[i]? = some b →
    Mask b cells ∧ (s.row i b.component).gated b cells ∧
    ((∀ check ∈ checks, i ∉ check.positions) → ∀ e ∈ b.fixed, value cells e = 0)

def sites : List (AbstractInteraction F) :=
  (s.layout.mapIdx fun i b => (s.row i b.component).ledger b).flatten

def count (name : String) (cells : Array F) : Nat :=
  let counts := s.layout.mapIdx fun i b =>
    (s.row i b.component).interactions.countP (·.channel.name == name)
  let hs := s.layout.map fun b =>
    TableSlots.height (eval (Environment.fromArray cells (.empty F)) b.input)
  (List.zipWith (fun n h => h * n) counts hs).sum

variable {P : TypeMap} [ProvableType P] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
  (ch : RawChannel F) (checks : List FixedCheck)

/-- The fixed part of a provider depends on its mode alone. In particular
it does not depend on the proof, the typed input or the witness function. -/
def columns (a : Component F) : Option (Nat × (UInt64 → List (Expression F))) :=
  match a.generation with
  | .demand _ => none
  | .preallocated mode => some (mode.height.toNat, FixedCellConstraints.expressions mode)

private def atBlock (off cap w : Nat) (data : Option (Nat × (UInt64 → List (Expression F)))) :
    List (Expression F) :=
  let x := varFromOffset (F := F) (TableSlots.Input w cap) off
  match data with
  | none => []
  | some (h, exprs) =>
    if h ≤ cap then (List.finRange cap).flatMap fun i =>
      let present := i.val < h
      (x.1[i] - .const (if present then 1 else 0)) ::
        (if present then (exprs (UInt64.ofNat i.val)).map (RowConstraints.onRow x.2[i]) else [])
    else [1]

private theorem fixed_eq (b : Block F) :
    b.fixed = atBlock b.offset b.capacity b.component.width (columns b.component) := by
  unfold Block.fixed columns
  cases b.component.generation <;> rfl

/-- Obligations at a single position. Fixed columns may be omitted only if
the same check will also replace them on the native side. -/
structure Matches (i : Nat) (a b : Component F) : Prop where
  gates : (s.row i a).constraints = b.operations.constraints
  ports : Same (s.row i a).interactions b.operations.interactions
  fixed : (∀ check ∈ checks, i ∉ check.positions) →
    columns a = columns b

/-- The external channel receives a separate ledger, so only the other
verifier channels need to agree. Channel names are unique in the ensemble. -/
structure Aligned : Prop where
  geometry : (s.layout.map fun b => (b.offset, b.capacity, b.component.width)) =
    ((blocks ens caps).map fun b => (b.offset, b.capacity, b.component.width))
  component : ∀ i a b, (s.layout.map Block.component)[i]? = some a →
    ens.tables[i]? = some b → s.Matches checks i a b
  registry : (s.channels.map fun k => (k.name, k.arity)) = (ens.channels.map fun k => (k.name, k.arity))
  verifier : ∀ name, name ≠ ch.name →
    s.verifier.filter (·.channel.name == name) =
      ens.verifierOperations.interactions.filter (·.channel.name == name)

variable {s ens caps ch checks}

private theorem Aligned.pair (h : s.Aligned ens caps ch checks)
    {i : Nat} {a b : Block F} (ha : s.layout[i]? = some a) (hb : (blocks ens caps)[i]? = some b) :
    (a.offset, a.capacity, a.component.width) = (b.offset, b.capacity, b.component.width) ∧
      s.Matches checks i a.component b.component := by
  constructor
  · have eq := congrArg (fun xs => xs[i]?) h.geometry
    simpa only [List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] using eq
  · apply h.component
    · rw [List.getElem?_map, ha]; rfl
    · rw [← blocks_components ens caps, List.getElem?_map, hb]; rfl

private theorem Aligned.ext {α : Type} (h : s.Aligned ens caps ch checks)
    (f : Nat → Block F → α) (g : Block F → α)
    (agree : ∀ i a b, (a.offset, a.capacity, a.component.width) = (b.offset, b.capacity, b.component.width) →
      s.Matches checks i a.component b.component → f i a = g b) :
    s.layout.mapIdx f = (blocks ens caps).map g := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx, List.getElem?_map]
  have eq := congrArg (fun xs => xs[i]?) h.geometry
  rw [List.getElem?_map, List.getElem?_map] at eq
  cases ha : s.layout[i]? <;> cases hb : (blocks ens caps)[i]? <;>
    simp only [ha, hb, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at eq ⊢
  exact agree i _ _ eq (h.pair ha hb).2

private theorem gate_eq (e : Equations F) (a b : Block F)
    (geo : (a.offset, a.capacity, a.component.width) = (b.offset, b.capacity, b.component.width))
    (gates : e.constraints = b.component.operations.constraints) (cells : Array F) :
    Mask a cells ∧ e.gated a cells ↔ Mask b cells ∧ Gated b cells := by
  simp only [Prod.mk.injEq] at geo
  let test (w cap off : Nat) (es : List (Expression F)) :=
    let x := varFromOffset (F := F) (TableSlots.Input w cap) off
    let flag (i : Fin cap) := value cells x.1[i]
    ((∀ i, flag i * (flag i - 1) = 0) ∧
      ∀ i : Fin (cap - 1), flag ⟨i.val + 1, by omega⟩ * (1 - flag ⟨i.val, by omega⟩) = 0) ∧
      ∀ i : Fin cap, ∀ g ∈ es, flag i * value cells (RowConstraints.onRow x.2[i] g) = 0
  change test a.component.width a.capacity a.offset e.constraints ↔
    test b.component.width b.capacity b.offset b.component.operations.constraints
  rw [geo.1, geo.2.1, geo.2.2, gates]

private theorem sites_eq (e : Equations F) (a b : Block F)
    (geo : (a.offset, a.capacity, a.component.width) = (b.offset, b.capacity, b.component.width))
    (ports : Same e.interactions b.component.operations.interactions) :
    Same (e.ledger a) b.ledger := by
  simp only [Prod.mk.injEq] at geo
  let atSlots (w cap off : Nat) :=
    let x := varFromOffset (F := F) (TableSlots.Input w cap) off
    (List.finRange cap).map fun i => (x.1[i], x.2[i])
  change Same ((atSlots a.component.width a.capacity a.offset).flatMap fun x =>
      (e.interactions.map (ChannelWiring.onCells x.2)).map (AbstractInteraction.guard x.1))
    ((atSlots b.component.width b.capacity b.offset).flatMap (TableSlots.ledger b.component.operations))
  rw [geo.1, geo.2.1, geo.2.2]
  exact Same.flatMap _ fun x => (ports.onCells x.2).guard x.1

theorem Aligned.sites (h : s.Aligned ens caps ch checks) :
    Same s.sites ((blocks ens caps).flatMap Block.ledger) := by
  rw [Same, Installation.sites, List.flatMap_def, List.map_flatten, List.map_flatten]
  apply congrArg List.flatten
  have eq := h.ext (fun i a => ((s.row i a.component).ledger a).map site)
    (fun b => b.ledger.map site) (fun _ a b geo same => sites_eq _ a b geo same.ports)
  apply List.ext_getElem?
  intro i
  simpa only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map, Function.comp_def]
    using congrArg (fun xs => xs[i]?) eq

theorem Aligned.count (h : s.Aligned ens caps ch checks) (k : RawChannel F) (cells : Array F) :
    s.count k.name cells = tableCount ens caps k cells := by
  have n := h.ext (fun i a => (s.row i a.component).interactions.countP (·.channel.name == k.name))
    (fun b => b.component.operations.interactions.countP (·.channel.name == k.name))
    (fun _ _ _ _ same => same.ports.count k.name)
  let ht (b : Block F) := TableSlots.height (eval (Environment.fromArray cells (.empty F)) b.input)
  have hs : s.layout.map ht = (blocks ens caps).map ht := by
    let read (g : Nat × Nat × Nat) := TableSlots.height (eval (Environment.fromArray cells (.empty F))
      (varFromOffset (F := F) (TableSlots.Input g.2.2 g.2.1) g.1))
    simpa only [List.map_map, Function.comp_def, read, ht, Block.input] using congrArg (List.map read) h.geometry
  dsimp only [Installation.count, tableCount, heights]
  rw [n, hs, List.zipWith_map_left, ← blocks_components ens caps, List.zipWith_map_left]

private theorem Aligned.rows_iff (h : s.Aligned ens caps ch checks) (cells : Array F) :
    s.rows cells checks ↔ (∀ b ∈ blocks ens caps, Mask b cells ∧ Gated b cells) ∧
      ReplaceFixed ens caps cells checks := by
  have iff (i : Nat) (a b : Block F) (ha : s.layout[i]? = some a)
      (hb : (blocks ens caps)[i]? = some b) :
      Mask a cells ∧ (s.row i a.component).gated a cells ∧
        ((∀ check ∈ checks, i ∉ check.positions) → ∀ e ∈ a.fixed, value cells e = 0) ↔
      (Mask b cells ∧ Gated b cells) ∧
        ((∀ check ∈ checks, i ∉ check.positions) → ∀ e ∈ b.fixed, value cells e = 0) := by
    obtain ⟨geo, same⟩ := h.pair ha hb
    rw [← and_assoc, gate_eq _ a b geo same.gates]
    refine and_congr Iff.rfl (imp_congr_right fun outside => ?_)
    simp only [Prod.mk.injEq] at geo
    have fixed : a.fixed = b.fixed := by
      rw [fixed_eq a, fixed_eq b, geo.1, geo.2.1, geo.2.2, same.fixed outside]
    rw [fixed]
  constructor
  · rintro ⟨valid, localRows⟩
    have checked (i : Nat) (b : Block F) (hb : (blocks ens caps)[i]? = some b) :
        (Mask b cells ∧ Gated b cells) ∧
          ((∀ check ∈ checks, i ∉ check.positions) → ∀ e ∈ b.fixed, value cells e = 0) := by
      have eq := congrArg (fun xs => xs[i]?) h.geometry
      simp only [List.getElem?_map, hb, Option.map_some] at eq
      obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp eq
      exact (iff i a b ha hb).mp (localRows i a ha)
    refine ⟨fun b mem => ?_, valid, fun i b hb => (checked i b hb).2⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    exact (checked i b hi).1
  · rintro ⟨localRows, valid, fixed⟩
    refine ⟨valid, fun i a ha => ?_⟩
    have eq := congrArg (fun xs => xs[i]?) h.geometry
    simp only [List.getElem?_map, ha, Option.map_some] at eq
    obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp eq.symm
    exact (iff i a b ha hb).mpr ⟨localRows b (List.mem_of_getElem? hb), fixed i b hb⟩

omit [FiniteField F] in
private theorem filter_sites {xs ys : List (AbstractInteraction F)} (same : Same xs ys) (name : String) :
    Same (xs.filter (·.channel.name == name)) (ys.filter (·.channel.name == name)) := by
  have eq := congrArg (fun zs => zs.filter (fun i => i.1 == name)) same
  simpa only [Same, List.filter_map, Function.comp_def, site] using eq

private theorem filter_balance (k : RawChannel F) (xs : List (AbstractInteraction F)) (cells : Array F) :
    Balance k (xs.filter (·.channel.name == k.name)) cells ↔ Balance k xs cells := by
  have eq : (xs.filter (·.channel.name == k.name)).filter (·.channel.name == k.name) =
      xs.filter (·.channel.name == k.name) := by
    simp only [List.filter_filter, Bool.and_self]
  dsimp only [Balance]
  rw [eq]

variable [ComputableRingChar F]

/-- Every ordinary channel checks its own shape, field bound and weighted polynomial. -/
def channelsHold (s : Installation F) (headerSize : Nat) (ch : RawChannel F) (cells : Array F) : Prop :=
  let header := varFromOffset (F := F) (fields headerSize) 0
  let xs := s.verifier.map (ChannelWiring.onCells header) ++ s.sites
  ∀ k ∈ s.channels, k.name ≠ ch.name →
    (Clean.Balance.logUp (F := F)).fits
      (s.verifier.countP (·.channel.name == k.name) + s.count k.name cells) = true ∧
    Balance k xs cells

private theorem Aligned.channels_iff (h : s.Aligned ens caps ch checks) (registered : ch ∈ ens.channels)
    {n : Nat} (cells : Vector F n) :
    s.channelsHold (size P) ch cells.toArray ↔ ∀ k ∈ ens.channels, k ≠ ch →
      (Clean.Balance.logUp (F := F)).fits (ens.interactionCount k.name (heights ens caps cells.toArray)) = true ∧
      Balance k (ledger ens caps) cells.toArray := by
  let x := varFromOffset (F := F) (fields (size P)) 0
  let xs := s.verifier.map (ChannelWiring.onCells x) ++ s.sites
  have equiv (a b : RawChannel F) (name : a.name = b.name) (arity : a.arity = b.arity)
      (other : b.name ≠ ch.name) :
      (Clean.Balance.logUp (F := F)).fits
        (s.verifier.countP (·.channel.name == a.name) + s.count a.name cells.toArray) = true ∧
        Balance a xs cells.toArray ↔
      (Clean.Balance.logUp (F := F)).fits (ens.interactionCount b.name (heights ens caps cells.toArray)) = true ∧
        Balance b (ledger ens caps) cells.toArray := by
    have select := h.verifier b.name other
    have count : s.verifier.countP (·.channel.name == b.name) =
        ens.verifierOperations.interactions.countP (·.channel.name == b.name) := by
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter, select]
    rw [name, count, h.count]
    refine and_congr Iff.rfl ?_
    rw [← filter_balance a, ← filter_balance b, name]
    apply Same.balance _ name arity
    rw [List.filter_append, ledger, List.filter_append]
    refine Same.append ?_ (filter_sites h.sites b.name)
    have eq := congrArg (List.map (ChannelWiring.onCells x)) select
    rw [ChannelWiring.row, List.filter_map, List.filter_map]
    exact congrArg (List.map site) eq
  constructor
  · intro ok b hb ne
    have other : b.name ≠ ch.name := fun eq =>
      ne (List.inj_on_of_nodup_map ens.unique_channel_names hb registered eq)
    have mem := List.mem_map_of_mem (f := fun k : RawChannel F => (k.name, k.arity)) hb
    rw [← h.registry] at mem
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
    obtain ⟨name, arity⟩ := Prod.mk.inj eq
    exact (equiv a b name arity other).mp (ok a ha (name ▸ other))
  · intro ok a ha ne
    have mem := List.mem_map_of_mem (f := fun k : RawChannel F => (k.name, k.arity)) ha
    rw [h.registry] at mem
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
    obtain ⟨name, arity⟩ := Prod.mk.inj eq.symm
    have other : b.name ≠ ch.name := name ▸ ne
    exact (equiv a b name arity other).mpr (ok b hb (fun e => other (congrArg RawChannel.name e)))

/-- The external demand and physical cells occupy disjoint, public ranges. -/
def external (s : Installation F) (ch : RawChannel F) {m n : Nat}
    (ports : List (AbstractInteraction F)) (occurrences : Nat) (x : Vector F m) (cells : Vector F n) : Prop :=
  let wires := varFromOffset (F := F) (ProvablePair (fields m) (fields n)) 0
  let xs := ports.map (ChannelWiring.onCells wires.1) ++ s.sites.map (ChannelWiring.onCells wires.2)
  (Clean.Balance.logUp (F := F)).fits (occurrences + s.count ch.name cells.toArray) = true ∧
    Balance ch xs (toElements (M := ProvablePair (fields m) (fields n)) (x, cells)).toArray

private theorem Aligned.external_iff (h : s.Aligned ens caps ch checks) {m n : Nat}
    (ports : List (AbstractInteraction F)) (occurrences : Nat) (x : Vector F m) (cells : Vector F n) :
    s.external ch ports occurrences x cells ↔ WithExternalDemand ens caps ch ports occurrences x cells := by
  unfold external WithExternalDemand
  rw [h.count]
  refine and_congr Iff.rfl (Same.balance ?_ rfl rfl _)
  exact Same.append rfl (h.sites.onCells _)

/-- Local and channel equations on a single opening. -/
def Holds (s : Installation F) (headerSize : Nat) (ch : RawChannel F) (checks : List FixedCheck)
    {m n : Nat} (ports : List (AbstractInteraction F)) (occurrences : Nat) (x : Vector F m) (cells : Vector F n) :
    Prop :=
  s.rows cells.toArray checks ∧ s.channelsHold headerSize ch cells.toArray ∧
    s.external ch ports occurrences x cells

/-- Recover the full native test at the very same assignment. The header is
read in place, with any public header equations supplied by the caller. -/
theorem Aligned.holds_iff (h : s.Aligned ens caps ch checks) (registered : ch ∈ ens.channels)
    (free : LookupFree ens.tables) (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    {m : Nat} (ports : List (AbstractInteraction F)) (occurrences : Nat)
    (x : Vector F m) (cells : Vector F (width ens caps)) :
    s.Holds (size P) ch checks ports occurrences x cells ↔
      Remaining ens caps ch (header P (Environment.fromArray cells.toArray (.empty F))) cells
        (ReplaceFixed ens caps cells.toArray checks) ∧
      WithExternalDemand ens caps ch ports occurrences x cells := by
  rw [Holds, h.rows_iff, h.channels_iff registered, h.external_iff, Remaining, LocalWith]
  rw [and_iff_right free, and_iff_right bounded, and_iff_right rfl]
  simp only [and_assoc]

end Installation
end CleanArkLib.TableSystem.Slots
