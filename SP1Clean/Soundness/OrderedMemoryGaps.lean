module

public import SP1Clean.Soundness.OrderedMemoryEnsemble

/-! # Untouched address gaps from the physical ordered Memory inventory

A registered active order edge runs between consecutive ranks on the exhaustive
boundary walk. Every decoded Memory record ends its own edge at address plus one.
This excludes such a record strictly inside another edge, including a gap ending
at the published terminal.
-/

public section

open Clean

namespace SP1Clean.Soundness.OrderedMemoryEnsemble
open Circuit Air.Flat SP1Clean.Channels SP1Clean.Semantics

private theorem walk_separates {E V : Type*} (edge : E → V × V) (rank : V → ℕ)
    {initial final : V} {path : List E} (walk : Multiset.Walk.IsWalk edge initial final path)
    (strict : ∀ e ∈ path, rank (edge e).1 < rank (edge e).2) :
    (∀ e ∈ path, rank initial ≤ rank (edge e).1) ∧
    ∀ e ∈ path, ∀ other ∈ path, rank (edge other).2 ≤ rank (edge e).1 ∨ rank (edge e).2 ≤ rank (edge other).2 := by
  induction path generalizing initial with
  | nil => simp
  | cons first tail ih =>
    obtain ⟨start,walk'⟩ := walk
    have step := strict first (.head _)
    obtain ⟨floor,separate⟩ := ih walk' (fun other mem => strict other (.tail _ mem))
    constructor
    · intro e inside
      rcases List.mem_cons.mp inside with rfl | later
      · rw [start]
      · exact (show rank initial ≤ rank (edge first).2 by rw [← start]; exact step.le).trans (floor e later)
    · intro e inside other seen
      rcases List.mem_cons.mp inside with rfl | later <;> rcases List.mem_cons.mp seen with rfl | rest
      · exact Or.inr le_rfl
      · exact Or.inr ((floor other rest).trans (strict other (.tail _ rest)).le)
      · exact Or.inl (floor e later)
      · exact separate e later other rest

namespace Inventory
variable {PublicIO : TypeMap} [ProvableType PublicIO] {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]
    {name : String} {spec : MemoryMsg (ZMod p) → Prop}
    (inventory : Inventory name spec) {aux : List (Component (ZMod p))} {channels : List (RawChannel (ZMod p))}
    {names : ((inventory.views.map (·.component) ++ aux).map (·.circuit.name)).Nodup}
    {chNames : (((OrderedBoundary.channel name).toRaw :: channels).map (·.name)).Nodup}
    {registration : ∀ c ∈ inventory.views.map (·.component) ++ aux, c.circuit.channels ⊆ (OrderedBoundary.channel name).toRaw :: channels}
    (w : EnsembleWitness (inventory.ensemble (PublicIO := PublicIO) aux channels names chNames registration))

omit [Fact (2^17 < p)] in
/-- An active indexed boundary row authenticates the absence of every Memory record whose
address-plus-one is strictly between its two actual cursor endpoints. -/
theorem gap_excludes_record
    (isolated : ∀ c ∈ aux, (OrderedBoundary.channel name).toRaw ∉ c.circuit.channels)
    (valid : ∀ t ∈ w.tables.take inventory.views.length, t.Spec)
    (balanced : w.BalancedChannel (OrderedBoundary.channel name).toRaw)
    (selected : inventory.Index × Environment (ZMod p)) (present : selected ∈ inventory.indexedRows w)
    (record : MemoryMsg (ZMod p)) (used : record ∈ inventory.records w) :
    let edge := (inventory.viewFor selected.1).edge selected.2
    (MemoryMsg.locOf record).busAddress + 1 ≤ Word.toNat edge.1 ∨
      Word.toNat edge.2 ≤ (MemoryMsg.locOf record).busAddress + 1 := by
  classical
  intro edge
  let physical := OrderedBoundaryEnsemble.rows w
  let proj := fun row : inventory.Index × Environment (ZMod p) => (inventory.viewFor row.1,row.2)
  have inside (row) (mem : row ∈ inventory.indexedRows w) : proj row ∈ physical := by
    change _ ∈ TransitionView.readActiveRows (inventory.tableIds.map inventory.viewFor) _
    rw [TransitionView.readActiveRows_eq_indexed]
    exact List.mem_map_of_mem mem
  have strict (row) (mem : row ∈ physical) : Word.toNat (row.1.edge row.2).1 < Word.toNat (row.1.edge row.2).2 := by
    have active := TransitionView.mem_readActiveRows.mp mem
    obtain ⟨id,_,same⟩ := List.mem_map.mp (TransitionView.readRows_view_mem _ _ row active.1)
    have checked := TransitionView.readRows_spec _ _ (OrderedBoundaryEnsemble.tables_aligned w) valid row active.1
    rw [← same] at active checked ⊢
    exact inventory.strict id row.2 checked active.2
  obtain ⟨path,walk,exhaustive⟩ := OrderedBoundaryEnsemble.exhaustiveTrail w isolated valid balanced strict
  have perm : path.Perm physical := Multiset.coe_eq_coe.mp exhaustive
  obtain ⟨row,mem,found⟩ := List.mem_filterMap.mp used
  have checked := inventory.indexedRows_spec_of_tables w valid row mem
  have address := (inventory.recordFor_spec row.1 row.2 checked (TransitionView.mem_readIndexedActiveRows.mp mem).2 record found).2
  have separated := (walk_separates _ Word.toNat walk (fun e member => strict e (perm.mem_iff.mp member))).2
    (proj selected) (perm.mem_iff.mpr (inside selected present)) (proj row) (perm.mem_iff.mpr (inside row mem))
  change Word.toNat ((inventory.viewFor row.1).edge row.2).2 ≤ Word.toNat edge.1 ∨
      Word.toNat edge.2 ≤ Word.toNat ((inventory.viewFor row.1).edge row.2).2 at separated
  rwa [address] at separated

end Inventory
end SP1Clean.Soundness.OrderedMemoryEnsemble
