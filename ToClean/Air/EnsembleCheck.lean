module

public import ToClean.Air.EnsembleBuild
public import ToClean.Air.FiniteLookup
public import ToClean.Air.LookupFree

/-! # Executable checking of finite ensemble witnesses

Clean's witness-generation checks reject legacy lookups and normalize away zero-multiplicity
occurrences. This addition authenticates finite lookup membership and proves an executable check
equivalent to the raw constraints and channel balances, including their occurrence bounds.

The checker evaluates Clean's canonical physical data and complete interaction ledger directly.
The public verifier contributes interactions, never a synthetic physical table. This API belongs
upstream beside ensemble checking; it has no serialization or witness-generation dependency.
-/

@[expose] public section

namespace Air.Flat

open Circuit

variable {F : Type} [FiniteField F]
variable {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}

/-- Finite lookup meanings and channel identities needed to execute the raw ensemble relation.
Component names and physical order are already authenticated by the ensemble itself. -/
structure EnsembleCheck (ens : Ensemble F PublicIO) where
  /-- Finite enumerations authenticated against the original lookup predicates. -/
  lookups : List (FiniteLookup F)
  lookups_unique : (lookups.map (fun lookup => lookup.table.name)).Nodup
  lookups_complete : ∀ component ∈ ens.tables, ∀ lookup ∈ component.operations.lookups,
    ∃ fixed ∈ lookups, fixed.table = lookup.table


/-- Check signed field balance on every message in the finite physical ledger. -/
def checkLogUpBalance (interactions : List (Interaction F)) : Bool :=
  interactions.all (fun interaction => balanceOf interactions interaction.msg == 0)

/-- Messages outside the enumerated support have zero balance as well. -/
theorem checkLogUpBalance_iff (interactions : List (Interaction F)) :
    checkLogUpBalance interactions = true ↔ LogUpBalanced interactions := by
  simp only [checkLogUpBalance, List.all_eq_true, beq_iff_eq, LogUpBalanced]
  constructor
  · intro checked message
    by_cases present : ∃ interaction ∈ interactions, interaction.msg = message
    · obtain ⟨interaction, member, rfl⟩ := present
      exact checked interaction member
    · have empty : interactions.filter (fun i => decide (i.msg = message)) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        intro i hi same
        exact present ⟨i, hi, same⟩
      simp [balanceOf, empty]
  · intro checked interaction _
    exact checked interaction.msg

/-- Check field balance and its complete physical occurrence bound, including disabled rows. -/
def checkInteractionBalance (characteristic : ℕ) (interactions : List (Interaction F)) : Bool :=
  decide (interactions.length < characteristic) && checkLogUpBalance interactions

theorem checkInteractionBalance_iff (characteristic : ℕ) (interactions : List (Interaction F)) :
    checkInteractionBalance characteristic interactions = true ↔
      interactions.length < characteristic ∧ LogUpBalanced interactions := by
  simp only [checkInteractionBalance, Bool.and_eq_true, decide_eq_true_eq, checkLogUpBalance_iff]

namespace EnsembleCheck

/-- An ensemble whose components have no lookup operations needs an empty fixed inventory. -/
def ofLookupFree (free : LookupFree ens.tables) : EnsembleCheck ens where
  lookups := []
  lookups_unique := .nil
  lookups_complete component member _ used := by
    rw [free component member] at used
    exact (List.not_mem_nil used).elim

/-- Membership in the authenticated finite lookup inventory. -/
def containsFixed (description : EnsembleCheck ens) (name : String) (entry : Array F) : Bool :=
  description.lookups.any (fun fixed => fixed.table.name == name &&
    fixed.rows.any (fun row => row.toArray == entry))

/-- Lookup names identify the original predicate, independently of the prover-data environment. -/
theorem containsFixed_iff (description : EnsembleCheck ens) {component : Component F}
    (member : component ∈ ens.tables) {lookup : Lookup F}
    (used : lookup ∈ component.operations.lookups) (env : Environment F) :
    description.containsFixed lookup.table.name (lookup.entry.map env).toArray = true ↔
      lookup.Contains env := by
  obtain ⟨fixed, fixedMem, tableEq⟩ := description.lookups_complete component member lookup used
  rcases lookup with ⟨table, entry⟩
  cases tableEq
  change description.containsFixed fixed.table.name (entry.map env).toArray = true ↔
    fixed.table.Contains (env.data.tables fixed.table.name fixed.table.arity) (entry.map env)
  rw [fixed.realizes]
  simp only [containsFixed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨selected, selectedMem, nameEq, row, rowMem, rowEq⟩
    have selectedEq := List.inj_on_of_nodup_map description.lookups_unique selectedMem fixedMem nameEq
    subst selected
    rw [Vector.toArray_inj.mp rowEq] at rowMem
    exact rowMem
  · intro member
    exact ⟨fixed, fixedMem, rfl, entry.map env, member, rfl⟩

/-- Evaluate the component's actual assertions and authenticated fixed lookups. -/
def checkRow (description : EnsembleCheck ens) (component : Component F)
    (env : Environment F) : Bool :=
  component.operations.constraints.all (fun expression => env expression == 0) &&
    component.operations.lookups.all (fun lookup =>
      description.containsFixed lookup.table.name (lookup.entry.map env).toArray)

/-- Row checking agrees with Clean's constraint predicate, including nested subcircuits. -/
theorem checkRow_iff (description : EnsembleCheck ens) {component : Component F}
    (member : component ∈ ens.tables) (env : Environment F) :
    description.checkRow component env = true ↔ component.operations.ConstraintsHold env := by
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    Operations.ConstraintsHold]
  apply and_congr_right
  intro _
  exact forall₂_congr fun lookup used => description.containsFixed_iff member used env

/-- Check every physical row under the canonical data of its containing witness. -/
def checkTable (description : EnsembleCheck ens) (table : Table F) : Bool :=
  table.table.all (fun row =>
    description.checkRow table.component (table.environment row))

/-- Finite table checking agrees with the table's raw constraints. -/
theorem checkTable_iff (description : EnsembleCheck ens) {table : Table F}
    (member : table.component ∈ ens.tables) :
    description.checkTable table = true ↔ table.Constraints := by
  simp only [checkTable, List.all_eq_true, Table.Constraints]
  exact forall₂_congr fun row _ => description.checkRow_iff member (table.environment row)

/-- Upstream unique channel registration identifies the complete ledger by name. -/
theorem interactionsNamed_eq (_description : EnsembleCheck ens) (witness : EnsembleWitness ens)
    {channel : RawChannel F} (registered : channel ∈ ens.channels) :
    witness.interactions.filter (fun interaction => interaction.channel.name == channel.name) =
      witness.interactionsWith channel :=
  (witness.interactionsWith_eq_filter_name registered).symm

variable [ComputableRingChar F]

/-- Check the occurrence bound on the same physical interactions used to check the balance.
Only a channel whose balance is delegated needs a separate count. -/
def checkChannel (ledger : List (Interaction F)) (ch : RawChannel F)
    (channels : String → Bool) (count : String → Nat) : Bool :=
  if channels ch.name then
    checkInteractionBalance (ComputableRingChar.char F) (ledger.filter fun i => i.channel.name == ch.name)
  else (Balance.logUp (F := F)).fits (count ch.name)

/-- Check selected rows and balances. A channel whose balance is delegated uses the supplied
physical count. The caller proves agreement with the complete ledger on those channels. -/
def checkSelectedWithCounts (description : EnsembleCheck ens) (w : EnsembleWitness ens)
    (tables channels : String → Bool) (count : String → Nat)
    (_counts : ∀ ch ∈ ens.channels, channels ch.name = false → count ch.name = (w.interactionsWith ch).length) : Bool :=
  let ledger := w.interactions
  w.tables.all (fun t => if tables t.component.circuit.name then description.checkTable t else true) &&
    ens.channels.all (fun ch => checkChannel ledger ch channels count)

/-- Exact counts on just the delegated channels suffice for the complete height condition. -/
theorem checkSelectedWithCounts_iff (description : EnsembleCheck ens) (w : EnsembleWitness ens)
    (tables channels : String → Bool) (count : String → Nat)
    (counts : ∀ ch ∈ ens.channels, channels ch.name = false → count ch.name = (w.interactionsWith ch).length) :
    description.checkSelectedWithCounts w tables channels count counts = true ↔ ens.interactionsFit .logUp w.heights ∧
      (∀ t ∈ w.tables, tables t.component.circuit.name = true → t.Constraints) ∧
      ∀ ch ∈ ens.channels, channels ch.name = true → LogUpBalanced (w.interactionsWith ch) := by
  have rows : (w.tables.all (fun t => if tables t.component.circuit.name then description.checkTable t else true)) = true ↔
      ∀ t ∈ w.tables, tables t.component.circuit.name = true → t.Constraints := by
    rw [List.all_eq_true]
    apply forall₂_congr
    intro t member
    by_cases on : tables t.component.circuit.name = true <;>
      simp [on, description.checkTable_iff (EnsembleWitness.component_mem_tables_of_mem member)]
  have check (ch : RawChannel F) (member : ch ∈ ens.channels) :
      checkChannel w.interactions ch channels count = true ↔
        (Balance.logUp (F := F)).fits (ens.interactionCount ch.name w.heights) = true ∧
        (channels ch.name = true → LogUpBalanced (w.interactionsWith ch)) := by
    rw [← w.length_interactionsWith member]
    cases on : channels ch.name with
    | false => simp [checkChannel,on,counts ch member on]
    | true => simp [checkChannel,on,description.interactionsNamed_eq w member,checkInteractionBalance_iff,Balance.logUp]
  simp only [checkSelectedWithCounts,Bool.and_eq_true,rows,List.all_eq_true,Ensemble.interactionsFit]
  constructor
  · rintro ⟨locals,checked⟩
    exact ⟨fun ch h => ((check ch h).mp (checked ch h)).1,locals,fun ch h => ((check ch h).mp (checked ch h)).2⟩
  · rintro ⟨fit,locals,balanced⟩
    exact ⟨locals,fun ch h => (check ch h).mpr ⟨fit ch h,balanced ch h⟩⟩

/-- Check selected physical tables and channel balances at the full submitted heights. -/
def checkSelected (description : EnsembleCheck ens) (witness : EnsembleWitness ens)
    (tables channels : String → Bool) : Bool :=
  description.checkSelectedWithCounts witness tables channels (fun name => ens.interactionCount name witness.heights)
    (fun _ member _ => (witness.length_interactionsWith member).symm)

/-- The native verifier checks the raw constraints and balances at the selected names. -/
theorem checkSelected_iff (description : EnsembleCheck ens) (w : EnsembleWitness ens) (tables channels : String → Bool) :
    description.checkSelected w tables channels = true ↔ ens.interactionsFit .logUp w.heights ∧
      (∀ t ∈ w.tables, tables t.component.circuit.name = true → t.Constraints) ∧
      ∀ ch ∈ ens.channels, channels ch.name = true → LogUpBalanced (w.interactionsWith ch) :=
  description.checkSelectedWithCounts_iff w tables channels _ fun _ member _ => (w.length_interactionsWith member).symm

/-- Discharge one installed table. Its rows still contribute to every height and ledger. -/
theorem checkSelected_split_table (description : EnsembleCheck ens) (w : EnsembleWitness ens)
    (tables channels : String → Bool) (t : Table F) (member : t ∈ w.tables)
    (active : tables t.component.circuit.name = true) :
    description.checkSelected w tables channels = true ↔
      description.checkSelected w (fun name => tables name && name != t.component.circuit.name) channels = true ∧
        t.Constraints := by
  rw [checkSelected_iff, checkSelected_iff]
  constructor
  · rintro ⟨fit, rows, ledger⟩
    exact ⟨⟨fit, fun u hu on => rows u hu (Bool.and_eq_true_iff.mp on).1, ledger⟩, rows t member active⟩
  · rintro ⟨⟨fit, rows, ledger⟩, paid⟩
    refine ⟨fit, ?_, ledger⟩
    intro u hu on
    by_cases same : u.component.circuit.name = t.component.circuit.name
    · exact (List.inj_on_of_nodup_map w.tables_unique_names hu member same) ▸ paid
    · exact rows u hu (by simp [on, same])

/-- Check all table constraints and occurrence bounds, and balance the selected registered channels. -/
def checkWitnessOn (description : EnsembleCheck ens) (witness : EnsembleWitness ens)
    (selected : String → Bool) : Bool :=
  description.checkSelected witness (fun _ => true) selected

/-- Checking a subset still enforces the full field capacity and every physical row constraint. -/
theorem checkWitnessOn_iff (description : EnsembleCheck ens) (witness : EnsembleWitness ens)
    (selected : String → Bool) :
    description.checkWitnessOn witness selected = true ↔
      ens.interactionsFit .logUp witness.heights ∧ witness.Constraints ∧
      ∀ ch ∈ ens.channels, selected ch.name = true → LogUpBalanced (witness.interactionsWith ch) := by
  simpa only [checkWitnessOn, EnsembleWitness.Constraints, forall_const] using
    description.checkSelected_iff witness (fun _ => true) selected

/-- Check raw constraints and balances without removing repeated or disabled interactions. -/
def checkWitness (description : EnsembleCheck ens) (witness : EnsembleWitness ens) : Bool :=
  description.checkWitnessOn witness (fun _ => true)

/-- Computed acceptance checks the height capacity as well as constraints and LogUp balance. -/
theorem checkWitness_iff (description : EnsembleCheck ens) (witness : EnsembleWitness ens) :
    description.checkWitness witness = true ↔
      ens.interactionsFit .logUp witness.heights ∧ witness.Constraints ∧ witness.Balanced .logUp := by
  simpa only [checkWitness, EnsembleWitness.Balanced, Balance.logUp, forall_const] using
    description.checkWitnessOn_iff witness (fun _ => true)

/-- Discharge one selected channel and keep the remaining selection. Field capacity
and row constraints stay in the residual verifier after each such step. -/
theorem checkWitnessOn_split (description : EnsembleCheck ens) (w : EnsembleWitness ens)
    (selected : String → Bool) (ch : RawChannel F) (registered : ch ∈ ens.channels)
    (active : selected ch.name = true) :
    description.checkWitnessOn w selected = true ↔
      description.checkWitnessOn w (fun name => selected name && name != ch.name) = true ∧
        LogUpBalanced (w.interactionsWith ch) := by
  rw [checkWitnessOn_iff, checkWitnessOn_iff]
  constructor
  · rintro ⟨fit, rows, all⟩
    exact ⟨⟨fit, rows, fun c used on => all c used (Bool.and_eq_true_iff.mp on).1⟩, all ch registered active⟩
  · rintro ⟨⟨fit, rows, rest⟩, paid⟩
    refine ⟨fit, rows, fun c used on => ?_⟩
    by_cases same : c.name = ch.name
    · have eq := description.interactionsNamed_eq w used
      rw [same, description.interactionsNamed_eq w registered] at eq
      exact eq ▸ paid
    · exact rest c used (by simp [on,same])

/-- A checked physical witness establishes the actual height-indexed LogUp statement. -/
theorem statement_of_checkWitness (description : EnsembleCheck ens) (witness : EnsembleWitness ens)
    (checked : description.checkWitness witness = true) :
    ens.Statement .logUp witness.publicInput witness.heights := by
  obtain ⟨fit, constraints, balanced⟩ := (description.checkWitness_iff witness).mp checked
  exact ⟨fit, witness, rfl, rfl, constraints, balanced⟩

/-- A raw height-indexed statement has exactly a checked physical witness for that header and every
slot height. -/
theorem statement_iff_exists_checkWitness (description : EnsembleCheck ens)
    (header : PublicIO F) (heights : List ℕ) :
    ens.Statement .logUp header heights ↔ ∃ witness : EnsembleWitness ens,
      witness.publicInput = header ∧ witness.heights = heights ∧ description.checkWitness witness = true := by
  constructor
  · rintro ⟨fit, witness, rfl, rfl, constraints, balanced⟩
    exact ⟨witness, rfl, rfl, (description.checkWitness_iff witness).mpr ⟨fit, constraints, balanced⟩⟩
  · rintro ⟨witness, rfl, rfl, checked⟩
    exact description.statement_of_checkWitness witness checked

end EnsembleCheck

end Air.Flat
