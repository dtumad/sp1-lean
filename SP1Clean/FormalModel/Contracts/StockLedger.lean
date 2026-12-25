module

public import SP1Clean.FormalModel.Contracts.StockMemoryLedger
import SP1ToMathlib.ListStateTraversal
import SP1Clean.Math.Address

/-! # What the three Core record scans establish together

Each scan compares different fields on the same ordered list. The first and last
records open the boundary values. At every intermediate cut the outgoing fields
on the left equal the incoming fields on the right. The memory scan also fixes
one proof nonce and one configuration across all positions.

These are public-field equalities. The global sum and the validity of the
underlying proofs have separate obligations.
-/

public section

namespace SP1Clean.FormalModel.StockLedger

open Semantics
open StockMemoryLedger (Lane encodeCursors)

private theorem initial {v : SP1PublicValues SP1Field} {entry : SP1Word48 SP1Field}
    (execution : StockExecutionChain.boot entry = StockExecutionChain.incoming v)
    (banks : StockCommitmentChain.initial = StockCommitmentChain.previous v)
    (keys : encodeCursors (fun _ => 0) = StockMemoryLedger.previous v) :
    v.InitialLedgerBoundary := by
  simp only [StockExecutionChain.boot, StockExecutionChain.incoming,
    StockExecutionChain.Coordinates.mk.injEq] at execution
  simp only [StockCommitmentChain.initial, StockCommitmentChain.previous,
    StockCommitmentChain.State.mk.injEq] at banks
  obtain ⟨_, clock, exitCode⟩ := execution
  obtain ⟨digest, deferred, flag, deferredFlag⟩ := banks
  have zero (lane : Lane) : (StockMemoryLedger.previous v lane).toNat = 0 := by
    rw [← keys]
    cases lane <;> rfl
  refine ⟨?_, ?_, ?_, zero .init, zero .finalize, zero .pageInit, zero .pageFinalize,
    exitCode.symm, flag.symm, deferredFlag.symm⟩
  · rw [← digest]
    simp [SP1WordDigestZero, SP1VectorZero]
  · rw [← deferred]
    simp [SP1VectorZero]
  · rw [← clock]
    rfl

private theorem terminal {v : SP1PublicValues SP1Field} {banks : CommitmentStatement}
    {stop : StockExecutionChain.Coordinates SP1Field} {keys : Lane → Nat}
    (execution : StockExecutionChain.outgoing v = stop) (halt : stop.pc = #v[1,0,0])
    (commit : StockCommitmentChain.current v = StockCommitmentChain.published banks)
    (endKeys : StockMemoryLedger.outgoing v = encodeCursors keys)
    (small : ∀ lane, keys lane < 2 ^ 48)
    (init : keys .init ≠ 0) (finalize : keys .finalize ≠ 0) :
    v.FinalLedgerBoundary 1 := by
  have pc : v.next_pc = #v[1,0,0] :=
    (congrArg StockExecutionChain.Coordinates.pc execution).trans halt
  have setPublic : v.commit_syscall = 1 := congrArg StockCommitmentChain.State.publicFlag commit
  have setDeferred : v.commit_deferred_syscall = 1 :=
    congrArg StockCommitmentChain.State.deferredFlag commit
  refine ⟨?_, ?_, ?_, setPublic, setDeferred⟩
  · rw [pc]
    rfl
  · change (StockMemoryLedger.outgoing v .init).toNat ≠ 0
    rw [endKeys]
    change Address.toNat (Address.ofNat (p := SP1Prime) (keys .init)) ≠ 0
    rwa [Address.toNat_ofNat _ (small .init)]
  · change (StockMemoryLedger.outgoing v .finalize).toNat ≠ 0
    rw [endKeys]
    change Address.toNat (Address.ofNat (p := SP1Prime) (keys .finalize)) ≠ 0
    rwa [Address.toNat_ofNat _ (small .finalize)]

private theorem adjacent {v w : SP1PublicValues SP1Field}
    (execution : StockExecutionChain.outgoing v = StockExecutionChain.incoming w)
    (banks : StockCommitmentChain.current v = StockCommitmentChain.previous w)
    (memory : (StockMemoryLedger.outgoing v, v.proof_nonce) =
      (StockMemoryLedger.previous w, w.proof_nonce)) :
    v.LedgerContinues w := by
  simp only [StockExecutionChain.outgoing, StockExecutionChain.incoming,
    StockExecutionChain.Coordinates.mk.injEq] at execution
  simp only [StockCommitmentChain.current, StockCommitmentChain.previous,
    StockCommitmentChain.State.mk.injEq] at banks
  obtain ⟨pc, clock, exitCode⟩ := execution
  obtain ⟨digest, deferred, flag, deferredFlag⟩ := banks
  obtain ⟨cursors, nonce⟩ := Prod.mk.inj memory
  exact ⟨digest, deferred, pc, clock, congrFun cursors .init, congrFun cursors .finalize,
    congrFun cursors .pageInit, congrFun cursors .pageFinalize, exitCode, flag, deferredFlag, nonce⟩

private theorem conforms {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig SP1Field}
    {v : SP1PublicValues SP1Field} (valid : config.WellFormed layout)
    (copied : v.mprotect = config.mprotect) : v.ConformsLayout layout := by
  cases layout with
  | base => exact copied.trans valid.2
  | mprotect =>
    obtain ⟨ext, present, flag, _⟩ := valid.2
    exact ⟨ext, copied.trans present, flag⟩

/-- The execution, commitment and memory checks establish the two aggregate boundaries,
all twelve links at every cut and a unique first marker. The key fixes one valid
configuration on all shards. Both layouts and both exit policies are covered. -/
theorem of_checks {D : Type} {key : SP1MachineVerifyingKey SP1Field D}
    {experimental : Bool} {layout : SP1PublicValuesLayout}
    {banks : CommitmentStatement} {tapes : List (List Machine.ExecutionEvent)}
    {batches : List StockMemoryLedger.Rows} {records : List (SP1PublicValues SP1Field)}
    (execution : StockExecutionChain.checkRecords key.pc_start experimental records = true)
    (commit : StockCommitmentChain.check banks tapes records = true)
    (memory : StockMemoryLedger.check layout key.untrusted_config batches records = true) :
    SP1PublicValues.AuthenticatedLedger 1 records ∧
      key.untrusted_config.WellFormed layout ∧
      ∀ shard ∈ (SP1ExecutionStatement.mk key records).shardStatements,
        shard.ConfigurationMatches ∧ shard.publicValues.ConformsLayout layout := by
  unfold StockMemoryLedger.check at memory
  obtain ⟨checked, opened⟩ := Bool.and_eq_true_iff.mp memory
  have valid := ((SP1UntrustedConfig.checkAir_iff ..).mp checked).1
  cases records with
  | nil => contradiction
  | cons first rest =>
    rw [List.head?_cons, Option.any_some] at opened
    obtain ⟨cursors, bounded, config⟩ := StockMemoryLedger.scan_cursors opened (fun _ => by decide)
    obtain ⟨_, nonzeroInit, nonzeroFinal⟩ := StockMemoryLedger.scan_terminal opened
    unfold StockExecutionChain.checkRecords StockExecutionChain.check at execution
    obtain ⟨count, executed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp execution).1
    rw [Option.any_eq_true] at executed
    obtain ⟨stop, path, halted⟩ := executed
    have exec := ((StockExecutionChain.scan_eq_some_iff ..).mp path).1
    have linked := ((StockCommitmentChain.check_iff ..).mp commit).1.1
    have banksPath := (StockCommitmentChain.scan_eq_some_iff ..).mp linked
    have ends := List.getLast?_eq_some_getLast (l := first :: rest) (by simp)
    obtain ⟨e₀, e, e₁⟩ := (List.cons_map_eq_map_append_singleton_iff ends).mp exec
    obtain ⟨c₀, c, c₁⟩ := (List.cons_map_eq_map_append_singleton_iff ends).mp banksPath
    obtain ⟨m₀, m, m₁⟩ := (List.cons_map_eq_map_append_singleton_iff ends).mp cursors
    refine ⟨⟨first, rest, _, rfl, ends, initial e₀ c₀ (congrArg Prod.fst m₀),
      terminal e₁ (beq_iff_eq.mp (Bool.and_eq_true_iff.mp halted).1) c₁
        (congrArg Prod.fst m₁) bounded nonzeroInit nonzeroFinal, ?_, beq_iff_eq.mp count⟩, valid, ?_⟩
    · apply List.isChain_iff_getElem.mpr
      exact fun i hi => adjacent (e.getElem i hi) (c.getElem i hi) (m.getElem i hi)
    · intro shard member
      unfold SP1ExecutionStatement.shardStatements at member
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
      exact ⟨config v hv, conforms valid (config v hv).2⟩

end SP1Clean.FormalModel.StockLedger
