module

public import ToClean.Air.TableSlots
public import ToClean.Air.PhysicalAssignment

/-! # Verifier-owned slot capacities for a flat ensemble

The layout reserves a flag and all physical cells for every possible row. Its
offsets and channel occurrences are independent of the private occupancy masks.
The verifier operations and all blocks share one assignment.
-/

@[expose] public section

namespace Clean.Air.Flat.SlotEnsemble
open Circuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- A component's fixed allocation in the verifier's flat input. -/
structure Block (F : Type) [FiniteField F] where
  /-- The original installed component, including its provider mode. -/
  component : Component F
  /-- Maximum number of occupied physical rows. -/
  capacity : Nat
  /-- First flag in the common field vector. -/
  offset : Nat

/-- Reserve the flags, followed by all physical row vectors, in registry order. -/
def layout (off : Nat) : List (Component F × Nat) → List (Block F)
  | [] => []
  | (c, cap) :: rest => ⟨c, cap, off⟩ :: layout (off + cap * (1 + c.width)) rest

/-- The complete layout depends only on the installed circuit and public capacities. -/
def blocks (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) : List (Block F) :=
  layout (size P) (ens.tables.zip caps.toList)

private theorem layout_components (off : Nat) (entries : List (Component F × Nat)) :
    (layout off entries).map Block.component = entries.map Prod.fst := by
  induction entries generalizing off with
  | nil => rfl
  | cons x rest ih => simp [layout, ih]

theorem blocks_components (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :
    (blocks ens caps).map Block.component = ens.tables := by
  simp [blocks, layout_components, List.map_fst_zip]

/-- Original expressions share the capacity-indexed physical input. -/
def Block.input (b : Block F) : Var (TableSlots.Input b.component.width b.capacity) F :=
  varFromOffset (TableSlots.Input b.component.width b.capacity) b.offset

/-- Pair each occupancy flag with the physical row it controls. -/
def Block.slots (b : Block F) : List (Var (TableSlots.Slot b.component.width) F) :=
  let input := b.input
  (List.finRange b.capacity).map fun i => (input.1[i], input.2[i])

/-- The physical cells selected by the same flags used in the channel constraints. -/
def Block.rows (b : Block F) (env : Environment F) : List (Array F) :=
  ((b.slots.filter fun s => env s.1 == 1).map fun s => (eval env s.2).toArray)

/-- Preserve every table occurrence at its public slot position. -/
def Block.ledger (b : Block F) : List (AbstractInteraction F) :=
  b.slots.flatMap (TableSlots.ledger b.component.operations)

/-- The private slots form an initial segment and its occupied rows pass their equations. -/
def Block.Checked (b : Block F) (env : Environment F) : Prop :=
  (TableSlots.block b.component.width b.capacity b.component.operations.constraints).Spec (eval env b.input)

theorem Block.mem_rows (b : Block F) (env : Environment F) (r : Array F) :
    r ∈ b.rows env ↔ ∃ i : Fin b.capacity, (eval env b.input.1)[i.val] = 1 ∧
      ((eval env b.input.2)[i.val]).toArray = r := by
  simp only [Block.rows, Block.slots, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, active⟩, equal⟩
    exact ⟨i, (ProvableType.Clean.getElem_eval_fields env _ i.val i.isLt).symm.trans active,
      (congrArg Vector.toArray (getElem_eval_vector env b.input.2 i.val i.isLt).symm).trans equal⟩
  · rintro ⟨i, active, rfl⟩
    refine ⟨(b.input.1[i], b.input.2[i]), ⟨⟨i, rfl⟩, ?_⟩, ?_⟩
    · exact (ProvableType.Clean.getElem_eval_fields env _ i.val i.isLt).trans active
    · exact congrArg Vector.toArray (getElem_eval_vector env b.input.2 i.val i.isLt)

/-- Original arithmetic row semantics for precisely the occupied physical cells. -/
theorem Block.checked_iff (b : Block F) (env : Environment F) :
    b.Checked env ↔ (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1) ∧
      ∀ r ∈ b.rows env, ∀ e ∈ b.component.operations.constraints, e.eval (.fromArray r (.empty F)) = 0 := by
  change (∃ k ≤ b.capacity, _ ∧ _) ↔ _
  simp only [circuit_norm]
  constructor
  · rintro ⟨k, room, mask, valid⟩
    refine ⟨⟨k, room, mask⟩, ?_⟩
    intro r mem
    obtain ⟨i, flag, rfl⟩ := (b.mem_rows env r).mp mem
    have inside : i.val < k := by
      by_contra outside
      have fixed := mask i
      simp only [outside, ↓reduceIte] at fixed
      exact zero_ne_one (fixed.symm.trans flag)
    exact valid i inside
  · rintro ⟨⟨k, room, mask⟩, valid⟩
    refine ⟨k, room, mask, ?_⟩
    intro i inside
    apply valid
    apply (b.mem_rows env _).mpr
    exact ⟨i, by simpa only [Fin.getElem_fin, inside, ↓reduceIte] using mask i, rfl⟩

/-- Decode private slots in their original order, removing only the vacant suffix. -/
theorem Block.rows_eq_opened (b : Block F) (env : Environment F)
    (valid : (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input).1) :
    b.rows env = (TableSlots.opened (eval env b.input)).map Vector.toArray := by
  rw [← TableSlots.select_eq_opened _ valid]
  simp [Block.rows, Block.slots, List.filter_map, List.map_map, Function.comp_def, circuit_norm,
    ProvableType.Clean.getElem_eval_fields, getElem_eval_vector]

private theorem Block.binary (b : Block F) (env : Environment F) (checked : b.Checked env) :
    ∀ s ∈ b.slots, IsBool (env s.1) := by
  obtain ⟨k, _, mask, _⟩ := checked
  intro s mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  have choice := mask i
  change IsBool (Expression.eval env b.input.1[i])
  rw [show Expression.eval env b.input.1[i] = (eval env b.input.1)[i] from
    ProvableType.Clean.getElem_eval_fields env _ i.val i.isLt]
  simp only [circuit_norm] at choice
  change IsBool ((eval env b.input.1)[i.val])
  rw [choice]
  split <;> simp [IsBool]

private theorem Block.balance (b : Block F) (env : Environment F) (data : ProverData F)
    (name : String) (key : Array F) (checked : b.Checked env) :
    balanceOf ((b.ledger.map (AbstractInteraction.eval env)).filter fun i => i.channel.name == name) key =
    balanceOf (((b.rows env).flatMap fun r => b.component.operations.interactionValues (.fromArray r data)).filter
      fun i => i.channel.name == name) key := by
  simpa only [Block.ledger, Block.rows, List.flatMap_map, Function.comp_def] using
    TableSlots.balance_slots b.component.operations b.slots env data name key (b.binary env checked)

/-- Verifier and table occurrences wired at their public maximum lengths. -/
def ledger (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) : List (AbstractInteraction F) :=
  ChannelWiring.row ens.verifierOperations (varFromOffset (fields (size P)) 0) ++
    (blocks ens caps).flatMap Block.ledger

/-- Read all submitted rows in native table order, retaining occupied zero-weight rows. -/
def rows (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (env : Environment F) : List (List (Array F)) :=
  (blocks ens caps).map (fun b => b.rows env)

private theorem table_balance (bs : List (Block F)) (ts : List (Table F)) (env : Environment F)
    (name : String) (key : Array F) (components : bs.map Block.component = ts.map Table.component)
    (cells : bs.map (fun b => b.rows env) = ts.map Table.table) (checked : ∀ b ∈ bs, b.Checked env) :
    balanceOf (((bs.flatMap Block.ledger).map (AbstractInteraction.eval env)).filter fun i => i.channel.name == name) key =
    balanceOf ((ts.flatMap Table.interactions).filter fun i => i.channel.name == name) key := by
  induction bs generalizing ts with
  | nil => cases ts <;> simp_all
  | cons b bs ih =>
    cases ts with
    | nil => simp at components
    | cons t ts =>
      obtain ⟨comp,cs⟩ := List.cons.inj components
      obtain ⟨head,rest⟩ := List.cons.inj cells
      change b.rows env = t.table at head
      simp only [List.flatMap_cons, List.map_append, List.filter_append, balanceOf_append]
      rw [b.balance env t.data name key (checked _ List.mem_cons_self), head, comp,
        ih ts cs rest (fun x hx => checked x (List.mem_cons_of_mem _ hx))]
      rfl

/-- Every message balance of the fixed circuit equals Clean's complete native
balance on precisely the rows opened by the private flags. -/
theorem balance_witness (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (env : Environment F) (w : EnsembleWitness ens)
    (header : eval env (varFromOffset (fields (size P)) 0 : Var (fields (size P)) F) = toElements w.publicInput)
    (cells : rows ens caps env = w.tables.map Table.table)
    (checked : ∀ b ∈ blocks ens caps, b.Checked env)
    (ch : RawChannel F) (registered : ch ∈ ens.channels) (key : Array F) :
    balanceOf (((ledger ens caps).map (AbstractInteraction.eval env)).filter fun i => i.channel.name == ch.name) key =
      balanceOf (w.interactionsWith ch) key := by
  rw [w.interactionsWith_eq_filter_name registered]
  simp only [ledger, EnsembleWitness.interactions, List.map_append, List.filter_append, balanceOf_append]
  rw [ChannelWiring.eval_row _ _ _ w.data, header,
    table_balance _ _ env ch.name key ((blocks_components ens caps).trans w.tables_map_component.symm) cells checked]
  rfl

private theorem channels (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :
    ∀ i ∈ ledger ens caps, i.channel ∈ ens.channels := by
  intro i mem
  rcases List.mem_append.mp mem with verifier | tables
  · obtain ⟨orig, used, rfl⟩ := List.mem_map.mp verifier
    change orig.channel ∈ ens.channels
    apply ens.verifier_channels
    apply Verifier.Operations.channel_mem_of_mem_interactions
    simpa only [Ensemble.verifierOperations, Verifier.Program.circuitOperations,
      Verifier.Operations.circuitOperations_interactions] using used
  · obtain ⟨b, present, contains⟩ := List.mem_flatMap.mp tables
    obtain ⟨slot, _, occurs⟩ := List.mem_flatMap.mp contains
    obtain ⟨rebased, source, rfl⟩ := List.mem_map.mp occurs
    obtain ⟨original, used, rfl⟩ := List.mem_map.mp source
    have registered : b.component ∈ ens.tables := blocks_components ens caps ▸ List.mem_map_of_mem present
    apply ens.tables_channels _ registered
    apply b.component.circuit.channels_subset b.component.rowInputVar b.component.rowOffset
    rw [Component.interactions_eq] at used
    exact List.mem_map.mpr ⟨original, used, rfl⟩

/-- Full input length, with an independent activity cell for each private slot. -/
def width (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) : Nat :=
  size P + ((blocks ens caps).map fun b => b.capacity * (1 + b.component.width)).sum

/-- Compile the selected channel against the full verifier-owned slot layout. -/
def channel? (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : RawChannel F) :=
  ChannelWiring.forChannel? (width ens caps) ch (ledger ens caps)

/-- Every registered channel has the same arity at every potential slot. -/
theorem channel_shape (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : RawChannel F)
    (registered : ch ∈ ens.channels) : ∀ i ∈ (ledger ens caps).filter (fun i => i.channel.name == ch.name),
      i.channel.arity = ch.arity := by
  intro i mem
  obtain ⟨used, same⟩ := List.mem_filter.mp mem
  exact congrArg RawChannel.arity (List.inj_on_of_nodup_map ens.unique_channel_names
    (channels ens caps i used) registered (beq_iff_eq.mp same))

/-- For any opening, these channel assertions are exactly native balance, including
tables whose entire public block is vacant. Clean's physical occurrence bound is
separately checked on the opened trace. -/
theorem channels_iff [ComputableRingChar F] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (cells : Vector F (width ens caps)) (w : EnsembleWitness ens) :
    let env := Environment.fromArray cells.toArray (.empty F)
    eval env (varFromOffset (fields (size P)) 0 : Var (fields (size P)) F) = toElements w.publicInput →
    rows ens caps env = w.tables.map Table.table → (∀ b ∈ blocks ens caps, b.Checked env) →
    ((∀ ch ∈ ens.channels, ∃ c, channel? ens caps ch = some c ∧ c.Spec cells) ↔ w.Balanced .logUp) := by
  intro env header opened checked
  apply forall₂_congr
  intro ch registered
  rw [channel?, ChannelWiring.forChannel?_iff]
  rw [and_iff_right (channel_shape ens caps ch registered)]
  apply forall_congr'
  intro key
  rw [balance_witness ens caps _ w header opened checked ch registered key]

/-- Read Clean's canonical header from the leading cells of the same assignment. -/
def header (P : TypeMap) [ProvableType P] (env : Environment F) : P F :=
  fromElements (eval env (varFromOffset (fields (size P)) 0 : Var (fields (size P)) F))

private theorem rowChecks (b : Block F) (t : Table F) (env : Environment F)
    (comp : b.component = t.component) (cells : b.rows env = t.table) (free : t.component.operations.lookups = []) :
    b.Checked env ↔ (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1) ∧ t.Constraints := by
  rw [b.checked_iff, cells]
  apply and_congr_right
  intro _
  rw [comp]
  apply forall₂_congr
  intro r _
  simp [Operations.ConstraintsHold, free]
  apply forall₂_congr
  intro e _
  rw [Expression.eval_congr (env := Environment.fromArray r (.empty F)) (env' := t.environment r) rfl e]

private theorem allRowChecks (bs : List (Block F)) (ts : List (Table F)) (env : Environment F)
    (components : bs.map Block.component = ts.map Table.component) (cells : bs.map (fun b => b.rows env) = ts.map Table.table)
    (free : ∀ t ∈ ts, t.component.operations.lookups = []) :
    (∀ b ∈ bs, b.Checked env) ↔
      (∀ b ∈ bs, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧ ∀ t ∈ ts, t.Constraints := by
  induction bs generalizing ts with
  | nil => cases ts <;> simp_all
  | cons b bs ih =>
    cases ts with
    | nil => simp at components
    | cons t ts =>
      obtain ⟨comp, rest⟩ := List.cons.inj components
      obtain ⟨row, tail⟩ := List.cons.inj cells
      simp only [List.forall_mem_cons, rowChecks b t env comp row (free _ List.mem_cons_self),
        ih ts rest tail (fun x hx => free x (List.mem_cons_of_mem _ hx))]
      tauto

/-- Constraints at public capacities. Structural fixed-column and occurrence bounds
use the native rows opened by the flags; the row and channel circuits use fixed wiring. -/
def Accepts [ComputableRingChar F] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (cells : Vector F (width ens caps)) : Prop :=
  let env := Environment.fromArray cells.toArray (.empty F)
  let arrays := rows ens caps env
  List.Forall₂ WitnessGeneration.Fits ens.tables arrays ∧
    ens.interactionsFit .logUp (arrays.map List.length) ∧ (∀ b ∈ blocks ens caps, b.Checked env) ∧
    ∀ ch ∈ ens.channels, ∃ c, channel? ens caps ch = some c ∧ c.Spec cells

/-- For lookup-free ensembles, accepting the public-capacity layout is equivalent
to native acceptance of exactly its occupied rows, in order, with valid prefix flags. -/
theorem accepts_iff [ComputableRingChar F] (ens : Ensemble F P) (free : LookupFree ens.tables)
    (caps : Vector Nat ens.tables.length) (cells : Vector F (width ens caps)) :
    let env := Environment.fromArray cells.toArray (.empty F)
    Accepts ens caps cells ↔
      (∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
      ∃ w, WitnessGeneration.assembleCells? ens (header P env) (rows ens caps env) = some w ∧
        (EnsembleCheck.ofLookupFree free).checkWitness w = true := by
  intro env
  let arrays := rows ens caps env
  let desc := EnsembleCheck.ofLookupFree free
  have bridge (w : EnsembleWitness ens) (built : WitnessGeneration.assembleCells? ens (header P env) arrays = some w) :
      (ens.interactionsFit .logUp (arrays.map List.length) ∧ (∀ b ∈ blocks ens caps, b.Checked env) ∧
        ∀ ch ∈ ens.channels, ∃ c, channel? ens caps ch = some c ∧ c.Spec cells) ↔
      (∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
        desc.checkWitness w = true := by
    obtain ⟨head, rs⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    have cs := (blocks_components ens caps).trans w.tables_map_component.symm
    have rc := allRowChecks (blocks ens caps) w.tables env cs rs.symm
      (fun t ht => free _ (EnsembleWitness.component_mem_tables_of_mem ht))
    have eqHead : eval env (varFromOffset (fields (size P)) 0 : Var (fields (size P)) F) = toElements w.publicInput := by
      rw [head, header, ProvableType.toElements_fromElements]
    have hs : arrays.map List.length = w.heights := by simp [← rs, EnsembleWitness.heights, List.map_map, Function.comp_def]
    rw [hs, desc.checkWitness_iff]
    constructor
    · rintro ⟨fits, checked, channels⟩
      obtain ⟨mask, constraints⟩ := rc.mp checked
      exact ⟨mask, fits, constraints, (channels_iff ens caps cells w eqHead rs.symm checked).mp channels⟩
    · rintro ⟨mask, fits, constraints, balance⟩
      have checked := rc.mpr ⟨mask, constraints⟩
      exact ⟨fits, checked, (channels_iff ens caps cells w eqHead rs.symm checked).mpr balance⟩
  constructor
  · rintro ⟨fits, ok⟩
    obtain ⟨w, built⟩ := Option.isSome_iff_exists.mp
      ((WitnessGeneration.assembleCells?_isSome_iff ens (header P env) arrays).mpr fits)
    obtain ⟨mask, valid⟩ := (bridge w built).mp ok
    exact ⟨mask, w, built, valid⟩
  · rintro ⟨mask, w, built, valid⟩
    exact ⟨(WitnessGeneration.assembleCells?_isSome_iff ens (header P env) arrays).mp
      (Option.isSome_iff_exists.mpr ⟨w, built⟩), (bridge w built).mpr ⟨mask, valid⟩⟩

end Clean.Air.Flat.SlotEnsemble
