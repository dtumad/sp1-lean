module

meta import SP1CleanTest.Alignment.Audit.BranchCompilerRoundTrip
meta import SP1CleanTest.Alignment.Support.BranchEnsembleFixture
meta import SP1CleanTest.Alignment.Support.BranchEnsembleInventory
public import SP1CleanTest.Alignment.Support.BranchEnsembleInventory

/-! # One official branch step and an accepted complete local host-ensemble witness

This is a concrete witness, not a generic completeness or final capstone theorem. The decoder,
official Sail retirement, canonical semantic projection, compiler payload, physical Branch row,
providers, fixed lookup meanings, complete target Memory and every registered channel meet here.
-/

public section

open Clean

namespace SP1Clean.Audit.BranchEnsemble

open SP1CleanTest.Alignment.InstalledAssembly
open SP1Clean.Export.InstalledAssembly
open Circuit Air.Flat SP1Clean.Semantics
open LeanRV64D LeanRV64D.Functions

/-- Every concrete input seed has a valid physical slot and exact input length. -/
theorem seeds_present : (seeds? target header consumerSeeds).isSome = true := by native_decide

/-- Exact successful provider construction, without a fallback witness. -/
@[expose] def activeSeeds : List Seed := (seeds? target header consumerSeeds).get seeds_present

/-- The actual finite inventory fits Clean's physical row-count type. -/
theorem activeSeeds_bounded : activeSeeds.length ≤ UInt64.size := by native_decide

/-- The actual witness on `HostFinalMemory.ensemble`, retaining its complete original registry. -/
@[expose] def activeWitness : EnsembleWitness (assembly (context target)) := witness target header activeSeeds activeSeeds_bounded

/-- All 100 tables remain installed, including empty instruction and host components. -/
theorem activeWitness_length : activeWitness.tables.length = 100 := by
  simpa only [activeWitness, witness, EnsembleWitness.ofTables_tables,
    withDerivedData, List.length_map, List.length_attach] using builtTables_length target activeSeeds activeSeeds_bounded

/-- Concrete execution of the generic authenticated checker accepts all rows and channels. -/
theorem active_checked : checkPhysical target header activeSeeds activeSeeds_bounded = true := by native_decide

/-- Raw Clean constraints and all channel balances hold on the original assembled witness. -/
theorem accepted : activeWitness.Constraints ∧ activeWitness.BalancedChannels := by
  obtain ⟨fit, constraints, balance⟩ :=
    (checkPhysical_iff target header activeSeeds activeSeeds_bounded).mp active_checked
  exact ⟨constraints, EnsembleWitness.balancedChannels_of_balanced
    (EnsembleWitness.interactionsFit_of_heights fit) balance⟩

/-- The original assembled Clean relation has this concrete public statement. -/
theorem statement : (assembly (context target)).Statement .logUp header activeWitness.heights :=
  (description (context target)).statement_of_checkWitness activeWitness active_checked

/-- The public header encodes the same ordinary clock and PC endpoints as the official step. -/
theorem public_endpoints :
    header.init_clk_low = 1 ∧ header.init_clk_high = 0 ∧
    header.final_clk_low = 9 ∧ header.final_clk_high = 0 ∧
    header.init_pc0.val + 65536 * header.init_pc1.val + 65536 ^ 2 * header.init_pc2.val = 65536 ∧
    header.final_pc0.val + 65536 * header.final_pc1.val + 65536 ^ 2 * header.final_pc2.val = 69628 := by
  native_decide

/-- The active instruction occupies the installed receipt-bearing Branch component. -/
theorem branch_component :
    (activeWitness.tables[18]'(by rw [activeWitness_length]; decide)).component = Soundness.ProtectedOrdinaryReceipt.component .branch := by
  exact (activeWitness.same_circuits 18 (by decide)).symm

/-- The assembled Branch table contains exactly the earlier compiler-built real row. -/
theorem actual_branch_row :
    (activeWitness.tables[18]'(by rw [activeWitness_length]; decide)).table = [BranchCompilerRoundTrip.row] := by native_decide

/-- The installed Branch row has its real selector enabled. -/
theorem branch_is_real :
    (BranchChip.component.rowInput BranchCompilerRoundTrip.env).is_real = 1 :=
  BranchCompilerRoundTrip.table_one_real_row.2

/-- Semantic and circuit evidence refer to the same decoded, compiled, normally retiring branch. -/
theorem joined (policy : HostPolicy) :
    source.realize = ⟨BranchCompilerRoundTrip.source, {}, 1⟩ ∧
    target.sail.memorySnapshot.Realizes BranchCompilerRoundTrip.target ∧
    (runSail (try_step 0 false)) BranchCompilerRoundTrip.source =
      .ok false BranchCompilerRoundTrip.target ∧
    ExecutionStep policy BranchCompilerRoundTrip.program source.realize .ordinary
      ⟨BranchCompilerRoundTrip.target, {}, 9⟩ ∧
    projectSP1Transition? BranchCompilerRoundTrip.program
      ⟨BranchCompilerRoundTrip.source, ⟨.ordinary, BranchCompilerRoundTrip.target⟩⟩ =
      some BranchCompilerRoundTrip.view ∧
    BranchCompilerRoundTrip.compiled? = some BranchCompilerRoundTrip.compiled ∧
    (activeWitness.tables[18]'(by rw [activeWitness_length]; decide)).table = [BranchCompilerRoundTrip.row] ∧
    activeWitness.Constraints ∧ activeWitness.BalancedChannels := by
  refine ⟨source_realizes, target_realizes, BranchCompilerRoundTrip.official_try_step, ?_,
    BranchCompilerRoundTrip.projected _, BranchCompilerRoundTrip.compiled_eq, actual_branch_row,
    accepted.1, accepted.2⟩
  rw [source_realizes]
  exact BranchCompilerRoundTrip.execution_step policy

/-- Named computed outcomes; exceptions and malformed outputs are rejected by the runner. -/
@[expose] def results : List (String × Bool × Bool) :=
  [("active-branch", true, check target header consumerSeeds),
    ("wrong-public-next-pc", false, check target { header with final_pc0 := 4096 } consumerSeeds),
    ("missing-authentication-row", false,
      check target header (consumerSeeds.eraseP fun seed => seed.table == 94)),
    ("duplicate-authentication-row", false, check target header (consumerSeeds ++ validatorSeeds.take 1)),
    ("changed-untouched-register", false,
      check { target with sail.registers := target.sail.registers.insert LeanRV64D.Register.x31 (1 : BitVec 64) }
        header consumerSeeds),
    ("empty-identity", true, check source identityHeader (emptyConsumers (context source))),
    ("changed-empty-target", false, check target identityHeader (emptyConsumers (context target))),
    ("wrong-execution-flag", false, check target { header with is_execution_shard := 0 } consumerSeeds),
    ("changed-host-output", false, check { target with host.stdout := [65] } header consumerSeeds),
    ("changed-hint-suffix", false, check { target with host.io.hints := [[]] } header consumerSeeds),
    ("malformed-seed-index", false, check target header (consumerSeeds ++ [Seed.ofCells 1009 []])),
    ("malformed-seed-length", false,
      check target header ({ branchSeed with cells := [] } :: consumerSeeds))]

end SP1Clean.Audit.BranchEnsemble
