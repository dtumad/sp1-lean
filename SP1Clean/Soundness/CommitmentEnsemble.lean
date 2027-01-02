module

public import SP1Clean.Native.Operations.CommitmentStatement
public import SP1Clean.Native.Operations.CommitmentBoundary
import SP1Clean.Proofs.Operations.CommitmentStatement
public import SP1Clean.Semantics.Host.BankReplay
public import ToClean.Air.Authentication
public import ToClean.Air.AppendedTables

/-! # Installing the immutable commitment statement

The fixed declaration provider and public assertions share one verifier-owned statement.
Existing physical positions are preserved. The new table uses Clean's ordinary preprocessed
payload provider; neither the prover's mutable bank nor per-call PublicValues echoes select it.
Forgetting the provider and the statement checks returns the original assembly's rows. Canonical
data changes only at the provider's name, so lookup-free original components keep their
constraints, and every original channel other than the declarations keeps its balance.

`Declared` records that each actual COMMIT/COMMIT_DEFERRED call carries the slot and word of a
declaration requested in a witness ledger. When the original components only pull declarations
and its verifier is silent on them, the balanced provider authenticates every request, so a
declared execution agrees with the immutable statement (`Declared.agrees`).
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.CommitmentEnsemble

open Circuit Air.Flat Semantics

variable {p : ℕ} [Fact p.Prime]

/-- Every actual commitment call names the slot and word of a declaration requested in the
witness ledger. It does not assert that any declaration occurs. -/
@[expose] def Declared {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble (ZMod p) PublicIO}
    (witness : EnsembleWitness ens) (events : List Machine.ExecutionEvent) : Prop :=
  ∀ (deferred : Bool) (call : Machine.CoreSyscallEvent), .syscall call ∈ events →
    call.rawCode = (bankKind deferred).code →
      ∃ (slot : Fin 8) (value : Word (ZMod p)),
        CommitmentDeclaration.channel.pulledValue
            (⟨if deferred then 1 else 0, slot.val, value, 1⟩ : CommitmentDeclaration.Row (ZMod p)) ∈
          witness.interactionsWith CommitmentDeclaration.channel.toRaw ∧
        call.arg1 = BitVec.ofNat 64 slot.val ∧ call.arg2 = Word.toBitVec64 value

namespace Declared

variable {PublicIO PublicIO' : TypeMap} [ProvableType PublicIO] [ProvableType PublicIO']
  {ens : Ensemble (ZMod p) PublicIO} {ens' : Ensemble (ZMod p) PublicIO'}
  {witness : EnsembleWitness ens} {events events' : List Machine.ExecutionEvent}

/-- Agreement concerns occurrences only, so reordering the events preserves it. -/
theorem of_perm (declared : Declared witness events') (perm : events.Perm events') :
    Declared witness events :=
  fun deferred call member code => declared deferred call (perm.mem_iff.mp member) code

/-- A larger ledger on the declaration channel retains every request. -/
theorem transfer (declared : Declared witness events) {other : EnsembleWitness ens'}
    (ledger : ∀ interaction ∈ witness.interactionsWith CommitmentDeclaration.channel.toRaw,
      interaction ∈ other.interactionsWith CommitmentDeclaration.channel.toRaw) :
    Declared other events := by
  intro deferred call member code
  obtain ⟨slot, value, pulled, arg1, arg2⟩ := declared deferred call member code
  exact ⟨slot, value, ledger _ pulled, arg1, arg2⟩

/-- Authenticated requests make every actual declaration agree with the statement. -/
theorem agrees [Fact (2 ^ 17 < p)] (declared : Declared witness events) (statement : CommitmentStatement)
    (authenticated : ∀ record, CommitmentDeclaration.channel.pulledValue record ∈
      witness.interactionsWith CommitmentDeclaration.channel.toRaw → record ∈ CommitmentDeclaration.rows statement) :
    statement.Matches events := by
  intro event member
  cases event with
  | ordinary => trivial
  | syscall call =>
      have agrees (deferred : Bool) : statement.MatchesDeclaration deferred call := by
        intro code
        obtain ⟨slot, value, pulled, arg1, arg2⟩ := declared deferred call member (by cases deferred <;> exact code)
        exact CommitmentDeclaration.matches_declaration_of_member statement deferred slot value call
          (authenticated _ pulled) arg1 arg2 code
      exact ⟨agrees false, agrees true⟩

end Declared

/-- Append the provider, retaining every original row, channel occurrence and table position. -/
@[expose] def withSource (statement : CommitmentStatement) (base : Ensemble (ZMod p) SP1PublicIO)
    (fresh : (CommitmentDeclaration.source (p := p) statement).circuit.name ∉ base.tables.map (·.circuit.name))
    (declarations : CommitmentDeclaration.channel.toRaw ∈ base.channels := by assumption) :
    Ensemble (ZMod p) SP1PublicIO :=
  base.appendTables [CommitmentDeclaration.source statement] (by simp)
    (by simpa using fresh)
    (by
      intro table member channel used
      obtain rfl := List.mem_singleton.mp member
      change channel ∈ [CommitmentDeclaration.channel.toRaw] at used
      exact (List.mem_singleton.mp used) ▸ declarations)

/-- The declaration source occupies the only new physical slot. -/
theorem sourceLayout (statement : CommitmentStatement) (base : Ensemble (ZMod p) SP1PublicIO)
    (fresh : (CommitmentDeclaration.source (p := p) statement).circuit.name ∉ base.tables.map (·.circuit.name))
    (declarations : CommitmentDeclaration.channel.toRaw ∈ base.channels) :
    Ensemble.AppendedTables base (withSource statement base fresh declarations)
      [CommitmentDeclaration.source statement] := ⟨rfl, rfl⟩

/-- Public bytes, deferred elements and flags are bound to the same fixed provider. -/
@[expose] def install (statement : CommitmentStatement) (base : Ensemble (ZMod p) SP1PublicIO)
    (fresh : (CommitmentDeclaration.source (p := p) statement).circuit.name ∉ base.tables.map (·.circuit.name))
    (declarations : CommitmentDeclaration.channel.toRaw ∈ base.channels := by assumption) :
    Ensemble (ZMod p) SP1PublicIO :=
  (CommitmentBoundary.checker statement).install (withSource statement base fresh declarations)

/-- Forget the statement checks and the appended provider, retaining every original physical row. -/
@[expose] def project {statement : CommitmentStatement} {base : Ensemble (ZMod p) SP1PublicIO}
    {fresh : (CommitmentDeclaration.source (p := p) statement).circuit.name ∉ base.tables.map (·.circuit.name)}
    {declarations : CommitmentDeclaration.channel.toRaw ∈ base.channels}
    (witness : EnsembleWitness (install statement base fresh declarations)) : EnsembleWitness base :=
  (sourceLayout statement base fresh declarations).project ((CommitmentBoundary.checker statement).project witness)

variable {statement : CommitmentStatement} {base : Ensemble (ZMod p) SP1PublicIO}
  {fresh : (CommitmentDeclaration.source (p := p) statement).circuit.name ∉ base.tables.map (·.circuit.name)}
    {declarations : CommitmentDeclaration.channel.toRaw ∈ base.channels}

@[simp] theorem project_publicInput (witness : EnsembleWitness (install statement base fresh declarations)) :
    (project witness).publicInput = witness.publicInput := rfl

/-- Lookup-free original components keep their constraints across the changed canonical data. -/
theorem project_constraints (witness : EnsembleWitness (install statement base fresh declarations))
    (lookupFree : LookupFree base.tables) (checked : witness.Constraints) :
    (project witness).Constraints :=
  (sourceLayout statement base fresh declarations).constraints _ lookupFree
    (((CommitmentBoundary.checker statement).project_constraints witness).mp checked)

/-- Every original channel except the declarations keeps its complete ledger and balance. -/
theorem project_balancedChannel (witness : EnsembleWitness (install statement base fresh declarations))
    (balanced : witness.BalancedChannels) (channel : RawChannel (ZMod p))
    (registered : channel ∈ base.channels) (different : channel ≠ CommitmentDeclaration.channel.toRaw) :
    (project witness).BalancedChannel channel := by
  have source := (((CommitmentBoundary.checker statement).project_balanced_iff witness).mp balanced).1
  have ledger := (sourceLayout statement base fresh declarations).ledger_of_silent
    ((CommitmentBoundary.checker statement).project witness) channel (by
      intro component member
      obtain rfl := List.mem_singleton.mp member
      change channel ∉ [CommitmentDeclaration.channel.toRaw]
      exact fun h => different (List.mem_singleton.mp h))
  change BalancedInteractions ((project witness).interactionsWith channel)
  unfold project
  rw [← ledger]
  exact source channel registered

/-- The statement checks establish its public encoding, including well-formedness. -/
theorem statement_spec (witness : EnsembleWitness (install statement base fresh declarations))
    (balanced : witness.BalancedChannels) : CommitmentBoundary.Spec statement witness.publicInput :=
  CommitmentBoundary.spec_of_checks statement
    (((CommitmentBoundary.checker statement).project_balanced_iff witness).mp balanced).2

/-- The installed verifier adds nothing on the declaration channel to the original one. -/
private theorem verifier_declarations (witness : EnsembleWitness (install statement base fresh declarations))
    (silent : ∀ env, base.verifierOperations.interactionValuesWith CommitmentDeclaration.channel.toRaw env = []) :
    witness.verifierInteractionsWith CommitmentDeclaration.channel.toRaw = [] := by
  change ((CommitmentBoundary.checker statement).install (withSource statement base fresh declarations)).verifierOperations.interactionValuesWith
    CommitmentDeclaration.channel.toRaw (Environment.fromInput witness.publicInput witness.data) = []
  rw [PublicVerifier.install_verifier_interactions_of_mem _
    (withSource statement base fresh declarations) _ _ declarations]
  exact silent _

/-- Requests of the original components survive forgetting the provider and the checks. -/
theorem project_declaration_mem (witness : EnsembleWitness (install statement base fresh declarations))
    {interaction : Interaction (ZMod p)}
    (member : interaction ∈ (project witness).interactionsWith CommitmentDeclaration.channel.toRaw) :
    interaction ∈ witness.interactionsWith CommitmentDeclaration.channel.toRaw := by
  let check := CommitmentBoundary.checker (p := p) statement
  have different : check.channel (withSource statement base fresh declarations) ≠
      CommitmentDeclaration.channel.toRaw := by
    intro eq
    apply check.channel_not_mem (withSource statement base fresh declarations)
    rw [eq]
    exact declarations
  have split := (check.project_interactions witness _ different).symm.trans
    ((sourceLayout statement base fresh declarations).ledger (check.project witness) _)
  exact (congrArg (fun entries => interaction ∈ entries) split).mpr (List.mem_append_left _ member)

/-- When the original components only pull declarations and its verifier is silent on them, the
fixed provider authenticates every request in the balanced ledger. -/
theorem declared_member (witness : EnsembleWitness (install statement base fresh declarations))
    (sources : ∀ component ∈ base.tables,
      component.Authenticates CommitmentDeclaration.channel (· ∈ CommitmentDeclaration.rows statement))
    (silent : ∀ env, base.verifierOperations.interactionValuesWith CommitmentDeclaration.channel.toRaw env = [])
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    (record : CommitmentDeclaration.Row (ZMod p))
    (pulled : CommitmentDeclaration.channel.pulledValue record ∈
      witness.interactionsWith CommitmentDeclaration.channel.toRaw) :
    record ∈ CommitmentDeclaration.rows statement := by
  have ledger : witness.interactionsWith CommitmentDeclaration.channel.toRaw =
      witness.tables.flatMap (·.interactionsWith CommitmentDeclaration.channel.toRaw) := by
    simp only [EnsembleWitness.interactionsWith, verifier_declarations witness silent, List.nil_append,
      EnsembleWitness.toTables, Tables.interactionsWith]
  have registered : CommitmentDeclaration.channel.toRaw ∈ (install statement base fresh declarations).channels :=
    List.mem_append_left _ declarations
  have bal := balanced _ registered
  change BalancedInteractions (witness.interactionsWith CommitmentDeclaration.channel.toRaw) at bal
  rw [ledger] at bal pulled
  apply authenticated_pull_of_tables witness.tables CommitmentDeclaration.channel _ ?_ bal record pulled
  intro table tableMem
  have component := EnsembleWitness.component_mem_tables_of_mem tableMem
  change table.component ∈ base.tables ++ [CommitmentDeclaration.source statement] at component
  rcases List.mem_append.mp component with original | provider
  · exact Table.Authenticates.of_component table _ _ (sources _ original) (constraints table tableMem)
  · exact CommitmentDeclaration.source_authenticates statement table (List.mem_singleton.mp provider)
      (constraints table tableMem)

end SP1Clean.Soundness.CommitmentEnsemble
