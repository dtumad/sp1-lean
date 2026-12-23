module

public import SP1Clean.Math.Address
public import Batteries.Data.List.Lemmas

/-! # Public records of the released Core verifier

`SP1PublicValues` names the fields of one Rust record. The verifier fixes a layout
and a machine key for the entire submission. `AuthenticatedLedger` states endpoint
conditions, adjacent equalities and the first-marker count on the decoded list.
`FormalModel.StockLedger.of_checks` derives it from the three executable record scans.

The native circuit has a smaller public input in `StateBoundary`. Global-sum
aggregation, proof verification and the validity of deferred proofs are separate
from the field equalities in this module.
-/

public section

namespace SP1Clean

/-- One 32-bit word represented by four byte limbs (`W1 = [F; 4]`). -/
abbrev SP1Word32 (F : Type) := Vector F 4

/-- One 48-bit address or pc represented by three 16-bit limbs (`W2 = [F; 3]`). -/
abbrev SP1Word48 (F : Type) := Vector F 3

/-- One timestamp represented by the upstream `(16, 8, 8, 16)` limbs (`W3 = [F; 4]`). -/
abbrev SP1Timestamp (F : Type) := Vector F 4

/-- The field representation of SP1's septic-curve cumulative-sum digest. -/
structure SP1SepticDigest (F : Type) where
  /-- Seven coefficients of the x-coordinate. -/
  x : Vector F 7
  /-- Seven coefficients of the y-coordinate. -/
  y : Vector F 7

/-- Public values present only when SP1 is built with the `mprotect` feature. -/
structure SP1MProtectPublicValues (F : Type) where
  /-- Selector for the configured trap handler. -/
  enable_trap_handler : F
  /-- Addresses of the three consecutive trap context words. -/
  trap_context : Vector (SP1Word48 F) 3
  /-- Start and end addresses of the untrusted memory region. -/
  untrusted_memory : Vector (SP1Word48 F) 2

/-- Verifying-key configuration corresponding to Rust's `UntrustedConfig`.  As with public values,
the `Option` is a type-level rendering of the compile-time `mprotect` layout choice, not data a
prover may select independently of the verifier. -/
structure SP1UntrustedConfig (F : Type) where
  /-- Flag permitting execution of untrusted code. -/
  enable_untrusted_programs : F
  /-- Trap and region settings when the key selects memory protection. -/
  mprotect : Option (SP1MProtectPublicValues F)

/-- The public portion of Rust's `MachineVerifyingKey`. Record-only operations are polymorphic
in the digest. The supervisor ELF constructor instantiates it with eight KoalaBear elements. -/
structure SP1MachineVerifyingKey (F Digest : Type) where
  /-- Program entry point in three little-endian limbs. -/
  pc_start : SP1Word48 F
  /-- Starting point for the global interaction sum. -/
  initial_global_cumulative_sum : SP1SepticDigest F
  /-- Commitment to the preprocessed tables, including program data. -/
  preprocessed_commit : Digest
  /-- Configuration applied to every shard under this key. -/
  untrusted_config : SP1UntrustedConfig F

/-- The full public record of one upstream SP1 core shard.

`mprotect = none` models the base layout and `some values` the feature-enabled extension.  The AIR
configuration must bind which variant is legal; a prover is not allowed to choose it per witness. -/
structure SP1PublicValues (F : Type) where
  /-- Public-output words carried in from the preceding shard. -/
  prev_committed_value_digest : Vector (SP1Word32 F) 8
  /-- Public-output words after this shard. Byte order is little-endian. -/
  committed_value_digest : Vector (SP1Word32 F) 8
  /-- Eight incoming field elements for the deferred proof digest. -/
  prev_deferred_proofs_digest : Vector F 8
  /-- Deferred proof digest passed to the following shard. -/
  deferred_proofs_digest : Vector F 8
  /-- Incoming program counter in three little-endian limbs. -/
  pc_start : SP1Word48 F
  /-- Outgoing program counter. The HALT sentinel is one. -/
  next_pc : SP1Word48 F
  /-- Exit value at the beginning of this shard. -/
  prev_exit_code : F
  /-- Exit value after this shard. The final value is visible to the SDK. -/
  exit_code : F
  /-- Set when the initial and final timestamps differ. -/
  is_execution_shard : F
  /-- Incoming memory initialization cursor in three 16-bit limbs. -/
  previous_init_addr : SP1Word48 F
  /-- Outgoing memory initialization cursor in three 16-bit limbs. -/
  last_init_addr : SP1Word48 F
  /-- Incoming memory finalization cursor in three 16-bit limbs. -/
  previous_finalize_addr : SP1Word48 F
  /-- Outgoing memory finalization cursor in three 16-bit limbs. -/
  last_finalize_addr : SP1Word48 F
  /-- Incoming page initialization cursor with a four-bit low limb. -/
  previous_init_page_idx : SP1Word48 F
  /-- Outgoing page initialization cursor with a four-bit low limb. -/
  last_init_page_idx : SP1Word48 F
  /-- Incoming page finalization cursor with a four-bit low limb. -/
  previous_finalize_page_idx : SP1Word48 F
  /-- Outgoing page finalization cursor with a four-bit low limb. -/
  last_finalize_page_idx : SP1Word48 F
  /-- Incoming timestamp, most significant limb first. -/
  initial_timestamp : SP1Timestamp F
  /-- Outgoing timestamp, most significant limb first. -/
  last_timestamp : SP1Timestamp F
  /-- Equality flag for the high halves of the two timestamps. -/
  is_timestamp_high_eq : F
  /-- Inverse witness for a nonzero high-half difference. -/
  inv_timestamp_high : F
  /-- Equality flag for the low halves of the two timestamps. -/
  is_timestamp_low_eq : F
  /-- Inverse witness for a nonzero low-half difference. -/
  inv_timestamp_low : F
  /-- Number of global memory initialization rows. -/
  global_init_count : F
  /-- Number of global memory finalization rows. -/
  global_finalize_count : F
  /-- Number of initial page permission rows. -/
  global_page_prot_init_count : F
  /-- Number of final page permission rows. -/
  global_page_prot_finalize_count : F
  /-- Total number of global interactions in this record. -/
  global_count : F
  /-- This shard’s contribution to the global interaction sum. -/
  global_cumulative_sum : SP1SepticDigest F
  /-- Incoming public-output commitment flag. -/
  prev_commit_syscall : F
  /-- Outgoing public-output commitment flag. -/
  commit_syscall : F
  /-- Incoming deferred commitment flag. -/
  prev_commit_deferred_syscall : F
  /-- Outgoing deferred commitment flag. -/
  commit_deferred_syscall : F
  /-- Inverse witness for the test against the initial clock. -/
  initial_timestamp_inv : F
  /-- Inverse witness excluding an outgoing clock of one on an active shard. -/
  last_timestamp_inv : F
  /-- Position marker counted once across the complete list of shards. -/
  is_first_execution_shard : F
  /-- Untrusted execution flag compared to the verifying key. -/
  is_untrusted_programs_enabled : F
  /-- Optional block before the nonce, selected by the verifier’s layout. -/
  mprotect : Option (SP1MProtectPublicValues F)
  /-- Four words that must agree at every position in the proof. -/
  proof_nonce : Vector F 4
  /-- Four reserved fields checked for zero in the named record. -/
  empty : Vector F 4

/-- Flatten the base (non-`mprotect`) Rust layout in exact `#[repr(C)]` field order.

The base record has 160 named fields and the `mprotect` variant has 176. Both
are padded to 187 field elements in a Core proof. `CoreProofValues` relates the
named prefix to the submitted array. -/
@[expose] def SP1PublicValues.toBaseVector {F : Type} (pv : SP1PublicValues F) : Vector F 160 :=
  pv.prev_committed_value_digest.flatten ++
  pv.committed_value_digest.flatten ++
  pv.prev_deferred_proofs_digest ++
  pv.deferred_proofs_digest ++
  pv.pc_start ++ pv.next_pc ++
  #v[pv.prev_exit_code, pv.exit_code, pv.is_execution_shard] ++
  pv.previous_init_addr ++ pv.last_init_addr ++
  pv.previous_finalize_addr ++ pv.last_finalize_addr ++
  pv.previous_init_page_idx ++ pv.last_init_page_idx ++
  pv.previous_finalize_page_idx ++ pv.last_finalize_page_idx ++
  pv.initial_timestamp ++ pv.last_timestamp ++
  #v[pv.is_timestamp_high_eq, pv.inv_timestamp_high,
    pv.is_timestamp_low_eq, pv.inv_timestamp_low,
    pv.global_init_count, pv.global_finalize_count,
    pv.global_page_prot_init_count, pv.global_page_prot_finalize_count,
    pv.global_count] ++
  pv.global_cumulative_sum.x ++ pv.global_cumulative_sum.y ++
  #v[pv.prev_commit_syscall, pv.commit_syscall,
    pv.prev_commit_deferred_syscall, pv.commit_deferred_syscall,
    pv.initial_timestamp_inv, pv.last_timestamp_inv,
    pv.is_first_execution_shard, pv.is_untrusted_programs_enabled] ++
  pv.proof_nonce ++ pv.empty

/-- The Rust feature selection is verifier configuration, not witness data. -/
inductive SP1PublicValuesLayout
  | base
  | mprotect
deriving DecidableEq, Repr

/-- The actual public statement presented to one upstream shard verifier.  The guest program is not
embedded here: it is bound by the verifying key's preprocessed commitment. -/
structure SP1ShardStatement (F Digest : Type) where
  /-- Key shared by the execution’s shards. -/
  verifyingKey : SP1MachineVerifyingKey F Digest
  /-- Named fields decoded from this shard’s submitted array. -/
  publicValues : SP1PublicValues F

/-- Public input to the composed execution theorem.  A proof-system adapter may expose only the
final recursive public values, but its recursion theorem must recover this ordered shard ledger
before the AIR results can be composed. -/
structure SP1ExecutionStatement (F Digest : Type) where
  /-- One verifying key for the entire submission. -/
  verifyingKey : SP1MachineVerifyingKey F Digest
  /-- Public records in submission order, including non-execution records. -/
  shards : List (SP1PublicValues F)

/-- View every entry in a composed ledger as a shard statement under the one machine verifying
key. -/
@[expose] def SP1ExecutionStatement.shardStatements {F Digest : Type}
    (statement : SP1ExecutionStatement F Digest) : List (SP1ShardStatement F Digest) :=
  statement.shards.map fun publicValues => ⟨statement.verifyingKey, publicValues⟩

/-- A field element used as a Boolean selector. -/
@[expose] def FieldBool {p : ℕ} (value : ZMod p) : Prop := value = 0 ∨ value = 1

/-- Canonical byte-limb encoding of a 32-bit public-value word. -/
@[expose] def SP1Word32.WellFormed {p : ℕ} (word : SP1Word32 (ZMod p)) : Prop :=
  ∀ value ∈ word.toList, value.val < 2 ^ 8

/-- Canonical 16-bit-limb encoding of a 48-bit address or pc. -/
@[expose] def SP1Word48.WellFormed {p : ℕ} (word : SP1Word48 (ZMod p)) : Prop :=
  ∀ value ∈ word.toList, value.val < 2 ^ 16

/-- The record format and the native address gadget impose the same limb bounds. -/
theorem SP1Word48.wellFormed_iff_bounded {p : ℕ} {word : SP1Word48 (ZMod p)} :
    word.WellFormed ↔ Address.Bounded word := by
  constructor
  · intro well i
    exact well _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt))
  · intro bounded a member
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp member)
    exact bounded ⟨i,hi⟩

/-- Canonical `(16, 8, 8, 16)` limb encoding of an upstream timestamp. -/
@[expose] def SP1Timestamp.WellFormed {p : ℕ} (timestamp : SP1Timestamp (ZMod p)) : Prop :=
  timestamp[0].val < 2 ^ 16 ∧ timestamp[1].val < 2 ^ 8 ∧
    timestamp[2].val < 2 ^ 8 ∧ timestamp[3].val < 2 ^ 16

/-- The feature-dependent portion agrees with the verifier's compiled layout. -/
@[expose] def SP1PublicValues.ConformsLayout {p : ℕ} (layout : SP1PublicValuesLayout)
    (pv : SP1PublicValues (ZMod p)) : Prop :=
  match layout with
  | .base => pv.mprotect = none
  | .mprotect => ∃ values, pv.mprotect = some values ∧ FieldBool values.enable_trap_handler

/-- The verifying key agrees with the verifier's compiled public-values/configuration layout. -/
@[expose] def SP1UntrustedConfig.WellFormed {p : ℕ} (layout : SP1PublicValuesLayout)
    (config : SP1UntrustedConfig (ZMod p)) : Prop :=
  FieldBool config.enable_untrusted_programs ∧ match layout with
    | .base => config.mprotect = none
    | .mprotect => ∃ values, config.mprotect = some values ∧
        FieldBool values.enable_trap_handler ∧
        (∀ address ∈ values.trap_context.toList, address.WellFormed) ∧
        ∀ address ∈ values.untrusted_memory.toList, address.WellFormed

/-- Range and selector hygiene for the field-valued part of the machine verifying key.  The PCS
adapter is separately responsible for validating `preprocessed_commit`. -/
@[expose] def SP1MachineVerifyingKey.WellFormed {p : ℕ} {Digest : Type}
    (layout : SP1PublicValuesLayout) (vk : SP1MachineVerifyingKey (ZMod p) Digest) : Prop :=
  vk.pc_start.WellFormed ∧ vk.untrusted_config.WellFormed layout

/-- Public configuration cells are copies of verifier-key metadata, not prover-selected flags. -/
@[expose] def SP1ShardStatement.ConfigurationMatches {p : ℕ} {Digest : Type}
    (statement : SP1ShardStatement (ZMod p) Digest) : Prop :=
  statement.publicValues.is_untrusted_programs_enabled =
      statement.verifyingKey.untrusted_config.enable_untrusted_programs ∧
    statement.publicValues.mprotect = statement.verifyingKey.untrusted_config.mprotect

/-- The execution-coordinate projection of one adjacent shard link. -/
@[expose] def SP1PublicValues.ExecutionContinues {p : ℕ} (previous next : SP1PublicValues (ZMod p)) : Prop :=
  previous.next_pc = next.pc_start ∧
    previous.last_timestamp = next.initial_timestamp ∧
    previous.exit_code = next.prev_exit_code

/-- Pairwise execution-coordinate continuity of an ordered shard ledger. -/
@[expose] def SP1PublicValues.ExecutionContinuous {p : ℕ}
    (shards : List (SP1PublicValues (ZMod p))) : Prop :=
  shards.IsChain ExecutionContinues

/-- Decode an upstream three-limb pc/address as a natural number. -/
@[expose] def SP1Word48.toNat {p : ℕ} (word : SP1Word48 (ZMod p)) : ℕ :=
  Address.toNat word

/-- Decode one four-byte public-value digest word in little-endian order. -/
@[expose] def SP1Word32.toNat {p : ℕ} (word : SP1Word32 (ZMod p)) : ℕ :=
  word[0].val + word[1].val * 2 ^ 8 + word[2].val * 2 ^ 16 + word[3].val * 2 ^ 24

/-- Decode an upstream timestamp using its `(16, 8, 8, 16)` big-endian limb weights. -/
@[expose] def SP1Timestamp.toNat {p : ℕ} (timestamp : SP1Timestamp (ZMod p)) : ℕ :=
  timestamp[0].val * 2 ^ 32 + timestamp[1].val * 2 ^ 24 +
    timestamp[2].val * 2 ^ 16 + timestamp[3].val

/-! ## Concrete recursive-shard ledger

The recursion circuit does substantially more than the execution-coordinate projection above.  Its
sequential compression loop carries every rolling value forward and checks it against the next
shard's `prev_*` field.  The definitions below transcribe that loop directly.  They intentionally do
not define septic-curve addition or deferred-proof verification: those are proof-system relations,
not equality links between public records. -/

/-- Every field element in a fixed-size vector is zero. -/
@[expose] def SP1VectorZero {p n : ℕ} (values : Vector (ZMod p) n) : Prop :=
  ∀ value ∈ values.toList, value = 0

/-- The byte-word public-values digest is the all-zero digest. -/
@[expose] def SP1WordDigestZero {p : ℕ} (digest : Vector (SP1Word32 (ZMod p)) 8) : Prop :=
  ∀ word ∈ digest.toList, SP1VectorZero word

/-- Exact intra-shard transition laws for the public-output digest and rolling COMMIT flag.  These
are consequences of the machine-level public-values AIR; importantly, they permit an unbacked
`0 → 1` flag transition and therefore assert no syscall-row existence. -/
structure SP1PublicValues.PublicCommitTransitionValid {p : ℕ}
    (publicValues : SP1PublicValues (ZMod p)) : Prop where
  monotone : publicValues.prev_commit_syscall = 1 → publicValues.commit_syscall = 1
  nonExecutionStable : publicValues.is_execution_shard = 0 →
    publicValues.prev_commit_syscall = publicValues.commit_syscall ∧
      publicValues.prev_committed_value_digest = publicValues.committed_value_digest
  nonzeroDigestStable : ¬ SP1WordDigestZero publicValues.prev_committed_value_digest →
    publicValues.prev_committed_value_digest = publicValues.committed_value_digest
  committedStable : publicValues.prev_commit_syscall = 1 →
    publicValues.prev_committed_value_digest = publicValues.committed_value_digest

/-- Deferred-proof counterpart of `PublicCommitTransitionValid`. -/
structure SP1PublicValues.DeferredCommitTransitionValid {p : ℕ}
    (publicValues : SP1PublicValues (ZMod p)) : Prop where
  monotone : publicValues.prev_commit_deferred_syscall = 1 →
    publicValues.commit_deferred_syscall = 1
  nonExecutionStable : publicValues.is_execution_shard = 0 →
    publicValues.prev_commit_deferred_syscall = publicValues.commit_deferred_syscall ∧
      publicValues.prev_deferred_proofs_digest = publicValues.deferred_proofs_digest
  nonzeroDigestStable : ¬ SP1VectorZero publicValues.prev_deferred_proofs_digest →
    publicValues.prev_deferred_proofs_digest = publicValues.deferred_proofs_digest
  committedStable : publicValues.prev_commit_deferred_syscall = 1 →
    publicValues.prev_deferred_proofs_digest = publicValues.deferred_proofs_digest

/-- All intra-shard rolling COMMIT transition laws enforced by the public-values AIR. -/
structure SP1PublicValues.CommitTransitionValid {p : ℕ}
    (publicValues : SP1PublicValues (ZMod p)) : Prop where
  publicCommit : publicValues.PublicCommitTransitionValid
  deferredCommit : publicValues.DeferredCommitTransitionValid

/-- Every equality checked between two consecutive core-shard public records by recursion's
compression loop.  Per-shard cumulative sums are deliberately absent: recursion combines them with
septic-curve addition rather than carrying one into the next record. -/
@[expose] def SP1PublicValues.LedgerContinues {p : ℕ} (previous next : SP1PublicValues (ZMod p)) : Prop :=
  previous.committed_value_digest = next.prev_committed_value_digest ∧
    previous.deferred_proofs_digest = next.prev_deferred_proofs_digest ∧
    previous.next_pc = next.pc_start ∧
    previous.last_timestamp = next.initial_timestamp ∧
    previous.last_init_addr = next.previous_init_addr ∧
    previous.last_finalize_addr = next.previous_finalize_addr ∧
    previous.last_init_page_idx = next.previous_init_page_idx ∧
    previous.last_finalize_page_idx = next.previous_finalize_page_idx ∧
    previous.exit_code = next.prev_exit_code ∧
    previous.commit_syscall = next.prev_commit_syscall ∧
    previous.commit_deferred_syscall = next.prev_commit_deferred_syscall ∧
    previous.proof_nonce = next.proof_nonce

/-- Exact pairwise continuity of an ordered core-shard ledger. -/
@[expose] def SP1PublicValues.LedgerContinuous {p : ℕ}
    (shards : List (SP1PublicValues (ZMod p))) : Prop :=
  shards.IsChain LedgerContinues

/-- Initial aggregate boundary imposed when a recursive proof is marked complete.  The timestamp
encoding is compared semantically (`toNat = 1`); `WellFormed` supplies its canonical limb bounds. -/
@[expose] def SP1PublicValues.InitialLedgerBoundary {p : ℕ} (publicValues : SP1PublicValues (ZMod p)) : Prop :=
  SP1WordDigestZero publicValues.prev_committed_value_digest ∧
    SP1VectorZero publicValues.prev_deferred_proofs_digest ∧
    publicValues.initial_timestamp.toNat = 1 ∧
    publicValues.previous_init_addr.toNat = 0 ∧
    publicValues.previous_finalize_addr.toNat = 0 ∧
    publicValues.previous_init_page_idx.toNat = 0 ∧
    publicValues.previous_finalize_page_idx.toNat = 0 ∧
    publicValues.prev_exit_code = 0 ∧
    publicValues.prev_commit_syscall = 0 ∧
    publicValues.prev_commit_deferred_syscall = 0

/-- Terminal aggregate boundary imposed by SP1 recursion for a complete proof.  `haltPc` is an
explicit parameter so this public-values module remains independent of the syscall semantics module;
the current Core target instantiates it with `1`. -/
@[expose] def SP1PublicValues.FinalLedgerBoundary {p : ℕ} (haltPc : ℕ)
    (publicValues : SP1PublicValues (ZMod p)) : Prop :=
  publicValues.next_pc.toNat = haltPc ∧
    publicValues.last_init_addr.toNat ≠ 0 ∧
    publicValues.last_finalize_addr.toNat ≠ 0 ∧
    publicValues.commit_syscall = 1 ∧
    publicValues.commit_deferred_syscall = 1

/-- Count marked records by position so a repeated record is counted twice. -/
@[expose] def FormalModel.StockExecutionChain.firstCount {p : ℕ}
    (records : List (SP1PublicValues (ZMod p))) : Nat :=
  (records.filter fun v => v.is_first_execution_shard = 1).length

/-- Exactly one position is marked as the first execution shard. Repeating an
identical marked record still counts twice. -/
@[expose] def SP1PublicValues.HasUniqueFirstExecutionShard {p : ℕ}
    (shards : List (SP1PublicValues (ZMod p))) : Prop :=
  FormalModel.StockExecutionChain.firstCount shards = 1

/-- Endpoint and continuity conditions on public records, including the marker
count. This predicate carries no proof of global-sum aggregation or of any shard. -/
@[expose] def SP1PublicValues.AuthenticatedLedger {p : ℕ} (haltPc : ℕ)
    (shards : List (SP1PublicValues (ZMod p))) : Prop :=
  ∃ first rest final,
    shards = first :: rest ∧
      shards.getLast? = some final ∧
      first.InitialLedgerBoundary ∧
      final.FinalLedgerBoundary haltPc ∧
      LedgerContinuous shards ∧
      HasUniqueFirstExecutionShard shards

/-- The full ledger continuity implies its execution-coordinate projection. -/
theorem SP1PublicValues.executionContinuous_of_ledgerContinuous {p : ℕ}
    {shards : List (SP1PublicValues (ZMod p))}
    (continuous : LedgerContinuous shards) : ExecutionContinuous shards := by
  apply List.IsChain.imp _ continuous
  intro a b edge
  obtain ⟨-, -, pc, timestamp, -, -, -, -, exitCode, -, -, -⟩ := edge
  exact ⟨pc, timestamp, exitCode⟩

/-- Range and Boolean hygiene common to the full upstream public-input AIR.  Digest and septic-curve
relations are intentionally separate semantic integrity predicates; this definition only prevents
non-canonical limb/selector encodings. -/
@[expose] def SP1PublicValues.WellFormed {p : ℕ} (layout : SP1PublicValuesLayout)
    (pv : SP1PublicValues (ZMod p)) : Prop :=
  (∀ word ∈ pv.prev_committed_value_digest.toList, word.WellFormed) ∧
  (∀ word ∈ pv.committed_value_digest.toList, word.WellFormed) ∧
  pv.pc_start.WellFormed ∧ pv.next_pc.WellFormed ∧
  pv.previous_init_addr.WellFormed ∧ pv.last_init_addr.WellFormed ∧
  pv.previous_finalize_addr.WellFormed ∧ pv.last_finalize_addr.WellFormed ∧
  pv.previous_init_page_idx.WellFormed ∧ pv.last_init_page_idx.WellFormed ∧
  pv.previous_finalize_page_idx.WellFormed ∧ pv.last_finalize_page_idx.WellFormed ∧
  pv.initial_timestamp.WellFormed ∧ pv.last_timestamp.WellFormed ∧
  FieldBool pv.is_execution_shard ∧ FieldBool pv.is_timestamp_high_eq ∧
  FieldBool pv.is_timestamp_low_eq ∧ FieldBool pv.prev_commit_syscall ∧
  FieldBool pv.commit_syscall ∧ FieldBool pv.prev_commit_deferred_syscall ∧
  FieldBool pv.commit_deferred_syscall ∧ FieldBool pv.is_first_execution_shard ∧
  FieldBool pv.is_untrusted_programs_enabled ∧ pv.ConformsLayout layout

/-- Project the execution-shard selector's canonical Boolean encoding from public-value hygiene. -/
theorem SP1PublicValues.executionShard_bool {p : ℕ} {layout : SP1PublicValuesLayout}
    {pv : SP1PublicValues (ZMod p)} (wellFormed : pv.WellFormed layout) :
    pv.is_execution_shard = 0 ∨ pv.is_execution_shard = 1 := by
  unfold SP1PublicValues.WellFormed FieldBool at wellFormed; tauto

/-- The shard's initial pc as a Sail-width bit-vector. -/
def SP1PublicValues.pcStartBits {p : ℕ} (pv : SP1PublicValues (ZMod p)) : BitVec 64 :=
  BitVec.ofNat 64 pv.pc_start.toNat

/-- The shard's final/next pc as a Sail-width bit-vector. -/
def SP1PublicValues.nextPcBits {p : ℕ} (pv : SP1PublicValues (ZMod p)) : BitVec 64 :=
  BitVec.ofNat 64 pv.next_pc.toNat

/-- The committed exit code as a Sail-width bit-vector. -/
def SP1PublicValues.exitCodeBits {p : ℕ} (pv : SP1PublicValues (ZMod p)) : BitVec 64 :=
  BitVec.ofNat 64 pv.exit_code.val

end SP1Clean
