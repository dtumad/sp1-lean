module

public import ToClean.Air.SlotStructure
public import ToClean.Circuit.AssertionList

/-! # Compile a public slot layout to one Clean assertion

For lookup-free ensembles whose public capacities fit the native index and channel
bounds, the same flat input feeds every occupied row, fixed column and registered
channel. The result is a regular `FormalAssertion` usable by arithmetic backends.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.SlotEnsemble
open Circuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- Substitute a flat physical assignment into the expressions of a structured input. -/
def rebind {I : TypeMap} [ProvableType I] {W : Nat} (wires : Var I F) (input : Var (fields W) F) : Var I F :=
  fromElements (M := I) ((toElements (M := I) wires).map (RowConstraints.onRow input))

theorem eval_rebind {I : TypeMap} [ProvableType I] {W : Nat} (env : Environment F)
    (wires : Var I F) (input : Var (fields W) F) :
    eval env (rebind wires input) = eval (Environment.fromArray (eval env input).toArray (.empty F)) wires := by
  apply ProvableType.toElements_inj_iff.mp
  simp only [ProvableType.Clean.toElements_eval, rebind, ProvableType.toElements_fromElements, Vector.map_map,
    Function.comp_def, RowConstraints.eval_onRow]

/-- Wire a structured assertion to the expressions of a flat physical layout. -/
def onFields {I : TypeMap} [ProvableType I] (W : Nat) (a : FormalAssertion F I) (wires : Var I F) :
    FormalAssertion F (fields W) :=
  a.contramap (rebind wires) (fun input => eval (Environment.fromArray input.toArray (.empty F)) wires)
    (fun env input => eval_rebind env wires input)

/-- Compile a registered channel directly from the installed operations. -/
def installedChannel (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (ch : {c // c ∈ ens.channels}) : FormalAssertion F (fields (width ens caps)) :=
  ChannelWiring.circuit (width ens caps) ch.val.arity
    ((ledger ens caps).filter (fun i => i.channel.name == ch.val.name)) (channel_shape ens caps _ ch.property)

private theorem installedChannel_eq (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (ch : {c // c ∈ ens.channels}) : channel? ens caps ch.val = some (installedChannel ens caps ch) := by
  simp only [channel?, ChannelWiring.forChannel?, dite_eq_left (channel_shape ens caps _ ch.property), installedChannel]

/-- Fixed columns and occupied rows checked independently of channel balance. -/
def rowAssertions (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :=
  let bs := blocks ens caps
  let W := width ens caps
  RowConstraints.assertions W (bs.flatMap Block.fixed) ::
    bs.map fun b => onFields W (TableSlots.block b.component.width b.capacity b.component.operations.constraints) b.input

theorem rowAssertions_spec (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (cells : Vector F (width ens caps)) :
    (FormalAssertion.all (rowAssertions ens caps)).Spec cells ↔
      let env := Environment.fromArray cells.toArray (.empty F)
      (∀ b ∈ blocks ens caps, b.Checked env) ∧ (∀ b ∈ blocks ens caps, ∀ e ∈ b.fixed, e.eval env = 0) := by
  simp only [FormalAssertion.all_spec, rowAssertions, List.forall_mem_cons, List.forall_mem_map,
    RowConstraints.assertions, List.forall_mem_flatMap, onFields, FormalAssertion.contramap, Block.Checked, and_comm]

/-- Fixed, occupied-row and channel assertions in their common physical layout. -/
def assertions (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :=
  rowAssertions ens caps ++ ens.channels.attach.map (installedChannel ens caps)

/-- The setup rejects unsupported lookups and public budgets exceeding the native
index or channel bound. All accepted setups contain only arithmetic subcircuits. -/
def circuit? [ComputableRingChar F] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :
    Option (FormalAssertion F (fields (width ens caps))) :=
  if ens.tables.all (fun c => c.operations.lookups.isEmpty) && caps.toList.all (fun n => decide (n ≤ UInt64.size)) &&
      ens.interactionsFit .logUp caps.toList then some (FormalAssertion.all (assertions ens caps)) else none

private theorem assertions_spec (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (cells : Vector F (width ens caps)) :
    (FormalAssertion.all (assertions ens caps)).Spec cells ↔
      let env := Environment.fromArray cells.toArray (.empty F)
      (∀ b ∈ blocks ens caps, b.Checked env) ∧ (∀ b ∈ blocks ens caps, ∀ e ∈ b.fixed, e.eval env = 0) ∧
      ∀ ch ∈ ens.channels, ∃ c, channel? ens caps ch = some c ∧ c.Spec cells := by
  rw [FormalAssertion.all_spec]
  simp only [assertions, rowAssertions, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_attach,
    true_implies, RowConstraints.assertions, List.forall_mem_flatMap, onFields, FormalAssertion.contramap, Block.Checked]
  constructor
  · rintro ⟨fixed, checked, channels⟩
    exact ⟨checked, fixed, fun ch h => ⟨_, installedChannel_eq ens caps ⟨ch, h⟩, channels ⟨ch, h⟩⟩⟩
  · rintro ⟨checked, fixed, channels⟩
    refine ⟨fixed, checked, ?_⟩
    intro ch
    obtain ⟨c, eqn, valid⟩ := channels ch.val ch.property
    rw [installedChannel_eq ens caps ch] at eqn
    exact Option.some.inj eqn ▸ valid

/-- A successfully compiled assertion has no semantic assumptions on the submitted fields. -/
theorem circuit?_assumptions [ComputableRingChar F] {ens : Ensemble F P} {caps : Vector Nat ens.tables.length}
    {c : FormalAssertion F (fields (width ens caps))} (built : circuit? ens caps = some c)
    (cells : Vector F (width ens caps)) : c.Assumptions cells := by
  unfold circuit? at built
  split at built
  · cases built
    simp only [FormalAssertion.all_assumptions, assertions, rowAssertions, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
      List.forall_mem_map, List.mem_attach, true_implies]
    exact ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  · contradiction

/-- The setup preconditions concern the public installation only. -/
theorem circuit?_isSome_iff [ComputableRingChar F] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :
    (circuit? ens caps).isSome = true ↔ LookupFree ens.tables ∧ (∀ n ∈ caps.toList, n ≤ UInt64.size) ∧
      ens.interactionsFit .logUp caps.toList = true := by
  unfold circuit?
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, decide_eq_true_eq, and_assoc] at h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨nofun, fun g => (h g).elim⟩

/-- The compiled arithmetic assertion is exactly the native slot acceptance predicate. -/
theorem circuit?_accepts_iff [ComputableRingChar F] {ens : Ensemble F P} {caps : Vector Nat ens.tables.length}
    {c : FormalAssertion F (fields (width ens caps))} (built : circuit? ens caps = some c)
    (cells : Vector F (width ens caps)) : c.Spec cells ↔ Accepts ens caps cells := by
  obtain ⟨_, bounds, fit⟩ := (circuit?_isSome_iff ens caps).mp (Option.isSome_iff_exists.mpr ⟨c, built⟩)
  unfold circuit? at built
  split at built
  · cases built
    exact (assertions_spec ens caps cells).trans (arithmetic_iff ens caps cells bounds fit).symm
  · contradiction

/-- For every flat assignment, the compiled assertion checks the native witness
assembled from precisely the occupied rows and leading header. -/
theorem circuit?_native_iff [ComputableRingChar F] {ens : Ensemble F P} {caps : Vector Nat ens.tables.length}
    {c : FormalAssertion F (fields (width ens caps))} (built : circuit? ens caps = some c)
    (cells : Vector F (width ens caps)) :
    let free := ((circuit?_isSome_iff ens caps).mp (Option.isSome_iff_exists.mpr ⟨c, built⟩)).1
    let env := Environment.fromArray cells.toArray (.empty F)
    c.Spec cells ↔ (∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
      ∃ w, WitnessGeneration.assembleCells? ens (header P env) (rows ens caps env) = some w ∧
        (EnsembleCheck.ofLookupFree free).checkWitness w = true :=
  (circuit?_accepts_iff built cells).trans (accepts_iff ens _ caps cells)

end Clean.Air.Flat.SlotEnsemble
