import SP1Clean.Alignment.Chips.LoadByteChip.Grounding
import SP1Clean.Alignment.Chips.LoadHalfChip.Grounding
import SP1Clean.Alignment.Chips.LoadWordChip.Grounding
import SP1Clean.Alignment.Chips.LoadDoubleChip.Grounding
import SP1Clean.Alignment.Chips.LoadX0Chip.Grounding
import SP1Clean.Alignment.Chips.StoreByteChip.Grounding
import SP1Clean.Alignment.Chips.StoreHalfChip.Grounding
import SP1Clean.Alignment.Chips.StoreWordChip.Grounding
import SP1Clean.Alignment.Chips.StoreDoubleChip.Grounding
import SP1Clean.Alignment.Chips.AddiChip.Grounding
import SP1Clean.Alignment.Chips.AddwChip.Grounding
import SP1Clean.Alignment.Chips.BitwiseChip.Grounding
import SP1Clean.Alignment.Chips.LtChip.Grounding
import SP1Clean.Alignment.Chips.ShiftLeftChip.Grounding
import SP1Clean.Alignment.Chips.ShiftRightChip.Grounding
import SP1Clean.Alignment.Chips.AluX0Chip.Grounding
import SP1Clean.Alignment.Chips.AddChip.Grounding
import SP1Clean.Alignment.Chips.SubChip.Grounding
import SP1Clean.Alignment.Chips.SubwChip.Grounding
import SP1Clean.Alignment.Chips.MulChip.Grounding
import SP1Clean.Alignment.Chips.DivRemChip.Grounding
import SP1Clean.Alignment.Chips.JalChip.Grounding
import SP1Clean.Alignment.Chips.UTypeChip.Grounding
import SP1Clean.Alignment.Chips.JalrChip.Grounding
import SP1Clean.Alignment.Chips.BranchChip.Grounding

/-! # Registered instruction grounding and refresh elimination -/

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.Target
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-! ## MemoryBump refresh facts (W3)

The refresh elimination needs, per active MemoryBump row: the exact Memory pair it contributes to
the balance (`memoryBump_producedMessages_eq`/`memoryBump_consumedMessages_eq`), the pushed
record's canonical clock facts (`memoryBump_pushedMessage_clkFacts`), and the `IsRefresh` shape —
same location and value, strictly later ℕ time (`memoryBump_isRefresh`).  Everything is derived
from the table constraints and grounded byte pulls; the two facts about the *pulled* record
(`ClkBound` and a bounded high limb) are received as explicit premises, derived at the capstone by
matching the pull against the produced side of the widened memory balance — never from a circular
memory-channel guarantee. -/

section BumpRefresh

variable [Fact (2 ^ 25 < p)]

open SP1Clean.Channels (byteChannel memoryChannel MemoryMsg)

omit [Fact (2 ^ 17 < p)] in
/-- The MemoryBump table's produced Memory ledger retains every active occurrence. -/
theorem memoryBump_producedMessages_eq
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints) :
    producedMessages (typedTableInteractionsWith (memoryBumpTable witness) memoryChannel) =
      (realMemoryBumpRows witness).map
        (fun row => MemoryBumpChip.pushedMessage (memoryBumpRow witness.data row)) := by
  have projection := memoryBumpRows_projection (memoryBumpTable witness) witness.data
    (memoryBumpTable_component witness)
    (constraints _ (List.getElem_mem (memoryBumpIndex_lt_tablesLength witness)))
  simpa only [activeSystemRows, realMemoryBumpRows, MemoryBumpChip.memoryPairs, List.filter_map,
    List.flatMap_map, List.map_cons, List.map_nil, Function.comp_def, ← List.map_eq_flatMap] using projection.1

omit [Fact (2 ^ 17 < p)] in
/-- The MemoryBump table's consumed Memory ledger retains every active occurrence. -/
theorem memoryBump_consumedMessages_eq
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints) :
    consumedMessages (typedTableInteractionsWith (memoryBumpTable witness) memoryChannel) =
      (realMemoryBumpRows witness).map
        (fun row => MemoryBumpChip.pulledMessage (memoryBumpRow witness.data row)) := by
  have projection := memoryBumpRows_projection (memoryBumpTable witness) witness.data
    (memoryBumpTable_component witness)
    (constraints _ (List.getElem_mem (memoryBumpIndex_lt_tablesLength witness)))
  simpa only [activeSystemRows, realMemoryBumpRows, MemoryBumpChip.memoryPairs, List.filter_map,
    List.flatMap_map, List.map_cons, List.map_nil, Function.comp_def, ← List.map_eq_flatMap] using projection.2

omit [Fact (2 ^ 17 < p)] in
/-- The Halt table's produced Memory ledger retains every active occurrence. -/
theorem halt_producedMessages_eq
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints) :
    producedMessages (typedTableInteractionsWith (haltTable witness) memoryChannel) =
      (realHaltRows witness).flatMap (fun row =>
        [HaltChip.memPushedMessage (haltRow witness.data row)
           (haltRow witness.data row).x5_memory 5 4,
         HaltChip.memPushedMessage (haltRow witness.data row)
           (haltRow witness.data row).x10_memory 10 3,
         HaltChip.memPushedMessage (haltRow witness.data row)
           (haltRow witness.data row).x11_memory 11 2]) := by
  have projection := haltRows_projection (haltTable witness) witness.data
    (haltTable_component witness)
    (constraints _ (List.getElem_mem (haltIndex_lt_tablesLength witness)))
  simpa only [activeSystemRows, realHaltRows, HaltChip.memoryPairs, List.filter_map,
    List.flatMap_map, List.map_cons, List.map_nil, Function.comp_def] using projection.1

omit [Fact (2 ^ 17 < p)] in
/-- The Halt table's consumed Memory ledger retains every active occurrence. -/
theorem halt_consumedMessages_eq
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints) :
    consumedMessages (typedTableInteractionsWith (haltTable witness) memoryChannel) =
      (realHaltRows witness).flatMap (fun row =>
        [HaltChip.memPulledMessage (haltRow witness.data row)
           (haltRow witness.data row).x5_memory 5,
         HaltChip.memPulledMessage (haltRow witness.data row)
           (haltRow witness.data row).x10_memory 10,
         HaltChip.memPulledMessage (haltRow witness.data row)
           (haltRow witness.data row).x11_memory 11]) := by
  have projection := haltRows_projection (haltTable witness) witness.data
    (haltTable_component witness)
    (constraints _ (List.getElem_mem (haltIndex_lt_tablesLength witness)))
  simpa only [activeSystemRows, realHaltRows, HaltChip.memoryPairs, List.filter_map,
    List.flatMap_map, List.map_cons, List.map_nil, Function.comp_def] using projection.2

omit [Fact (2 ^ 17 < p)] in
/-- The SyscallInstrs table's produced Memory ledger retains every active occurrence. -/
theorem syscallInstrs_producedMessages_eq
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints) :
    producedMessages (typedTableInteractionsWith (syscallInstrsTable witness) memoryChannel) =
      (realSyscallInstrsRows witness).flatMap (fun row =>
        [SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
           (syscallInstrsRow witness.data row).op_a 4 (syscallInstrsRow witness.data row).op_a_value,
         SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
           (syscallInstrsRow witness.data row).op_b 3 (syscallInstrsRow witness.data row).op_b_memory.prev_value,
         SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
           (syscallInstrsRow witness.data row).op_c 2 (syscallInstrsRow witness.data row).op_c_memory.prev_value]) := by
  have projection := syscallRows_projection (syscallInstrsTable witness) witness.data
    (syscallInstrsTable_component witness)
    (constraints _ (List.getElem_mem (syscallInstrsIndex_lt_tablesLength witness)))
  simpa only [activeSystemRows, realSyscallInstrsRows, SyscallInstrsChip.memoryPairs, List.filter_map,
    List.flatMap_map, List.map_cons, List.map_nil, Function.comp_def] using projection.1

omit [Fact (2 ^ 17 < p)] in
/-- The SyscallInstrs table's consumed Memory ledger retains every active occurrence. -/
theorem syscallInstrs_consumedMessages_eq
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints) :
    consumedMessages (typedTableInteractionsWith (syscallInstrsTable witness) memoryChannel) =
      (realSyscallInstrsRows witness).flatMap (fun row =>
        [SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
           (syscallInstrsRow witness.data row).op_a_memory (syscallInstrsRow witness.data row).op_a,
         SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
           (syscallInstrsRow witness.data row).op_b_memory (syscallInstrsRow witness.data row).op_b,
         SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
           (syscallInstrsRow witness.data row).op_c_memory (syscallInstrsRow witness.data row).op_c]) := by
  have projection := syscallRows_projection (syscallInstrsTable witness) witness.data
    (syscallInstrsTable_component witness)
    (constraints _ (List.getElem_mem (syscallInstrsIndex_lt_tablesLength witness)))
  simpa only [activeSystemRows, realSyscallInstrsRows, SyscallInstrsChip.memoryPairs, List.filter_map,
    List.flatMap_map, List.map_cons, List.map_nil, Function.comp_def] using projection.2

omit [Fact (2 ^ 17 < p)] in
/-- On a shard with no active syscall row the `SyscallInstrs` table produces no Memory message. -/
theorem syscallInstrs_producedMessages_nil_of_inactive
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints)
    (inactive : realSyscallInstrsRows witness = []) :
    producedMessages (typedTableInteractionsWith (syscallInstrsTable witness) memoryChannel)
      = [] := by
  rw [syscallInstrs_producedMessages_eq witness constraints, inactive, List.flatMap_nil]

omit [Fact (2 ^ 17 < p)] in
/-- On a shard with no active syscall row the `SyscallInstrs` table consumes no Memory message. -/
theorem syscallInstrs_consumedMessages_nil_of_inactive
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints)
    (inactive : realSyscallInstrsRows witness = []) :
    consumedMessages (typedTableInteractionsWith (syscallInstrsTable witness) memoryChannel)
      = [] := by
  rw [syscallInstrs_consumedMessages_eq witness constraints, inactive, List.flatMap_nil]

omit [Fact (2 ^ 17 < p)] in
/-- On a shard with no active Halt row the Halt table produces no Memory message. -/
theorem halt_producedMessages_nil_of_haltFree
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints)
    (haltFree : realHaltRows witness = []) :
    producedMessages (typedTableInteractionsWith (haltTable witness) memoryChannel) = [] := by
  rw [halt_producedMessages_eq witness constraints, haltFree, List.flatMap_nil]

omit [Fact (2 ^ 17 < p)] in
/-- On a shard with no active Halt row the Halt table consumes no Memory message. -/
theorem halt_consumedMessages_nil_of_haltFree
    (witness : EnsembleWitness (sp1Ensemble (p := p))) (constraints : witness.Constraints)
    (haltFree : realHaltRows witness = []) :
    consumedMessages (typedTableInteractionsWith (haltTable witness) memoryChannel) = [] := by
  rw [halt_consumedMessages_eq witness constraints, haltFree, List.flatMap_nil]

omit [Fact (2 ^ 25 < p)] in
/-- A `⟨3, 0, b, c⟩` paired-`U8Range` byte pull's guarantee bounds both checked scalars (the pair
companion of `val_lt_of_byteRangePull_guarantee`). -/
private theorem val_lt_of_byteU8PairPull_guarantee
    (gate b c : Expression (ZMod p)) (env : Environment (ZMod p))
    (guarantee : ((byteChannel (p := p)).pulledIf gate
      (⟨3, 0, b, c⟩ : ByteRow (Expression (ZMod p)))).toRaw.Guarantees env)
    (real : Expression.eval env gate = 1) :
    (Expression.eval env b).val < 2 ^ 8 ∧ (Expression.eval env c).val < 2 ^ 8 := by
  have typed := (ChannelInteraction.toRaw_guarantees env
    ((byteChannel (p := p)).pulledIf gate
      (⟨3, 0, b, c⟩ : ByteRow (Expression (ZMod p))))).mp guarantee
  have spec := typed (by rfl) (by simpa only [circuit_norm] using real)
  change ByteRowSpec (Eval.eval env ((byteChannel (p := p)).pulledIf gate
    (⟨3, 0, b, c⟩ : ByteRow (Expression (ZMod p)))).msg) at spec
  have msgEq : Eval.eval env ((byteChannel (p := p)).pulledIf gate
      (⟨3, 0, b, c⟩ : ByteRow (Expression (ZMod p)))).msg =
      (⟨3, 0, Expression.eval env b, Expression.eval env c⟩ : ByteRow (ZMod p)) := by
    dsimp only [Channel.pulledIf, pulledIf]
    simp only [ProvableStruct.eval_eq_eval, ProvableStruct.structEvalLiteralProc, Expression.eval]
  rw [msgEq] at spec
  exact (byteRowSpec_u8range_pair _ _).mp spec

/-- **The byte-grounded half of one active MemoryBump row's evidence**, over an abstract row
variable: the four refreshed-clock limb ranges and the two difference-limb ranges, each read off the
matching `is_real`-gated byte pull.  Split from the assert half below so each keeps its own
elaboration budget (`docs/agents/proof-patterns.md` — the per-declaration cumulative overflow). -/
private theorem memoryBump_byteEvidence_of_env
    (r : Var MemoryBumpChip.Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p))
    (byteG : ((MemoryBumpChip.main r).operations offset).ChannelGuarantees
      byteChannel.toRaw env)
    (real : Expression.eval env r.is_real = 1) :
    (Expression.eval env r.clk_0_16).val < 2 ^ 16 ∧
    (Expression.eval env r.clk_32_48).val < 2 ^ 16 ∧
    (Expression.eval env r.clk_16_24).val < 2 ^ 8 ∧
    (Expression.eval env r.clk_24_32).val < 2 ^ 8 ∧
    (Expression.eval env r.access.access_timestamp.diff_low_limb).val < 2 ^ 16 ∧
    (Expression.eval env r.access.access_timestamp.diff_high_limb).val < 2 ^ 8 := by
  rw [Operations.ChannelGuarantees, Operations.forall_interactions_iff] at byteG
  have b016 := val_lt_of_byteRangePull_guarantee r.is_real r.clk_0_16 env
    (byteG.1 _ (by
      change _ ∈ Operations.shallowInteractions
        ([.assert _, .interact _, .interact _, .interact _, .interact _, .assert _, .assert _,
          .assert _, .interact _, .interact _, .interact _, .interact _] : Operations (ZMod p))
      simp only [circuit_norm, Operations.shallowInteractions, List.mem_cons, true_or]) rfl) real
  have b3248 := val_lt_of_byteRangePull_guarantee r.is_real r.clk_32_48 env
    (byteG.1 _ (by
      change _ ∈ Operations.shallowInteractions
        ([.assert _, .interact _, .interact _, .interact _, .interact _, .assert _, .assert _,
          .assert _, .interact _, .interact _, .interact _, .interact _] : Operations (ZMod p))
      simp only [circuit_norm, Operations.shallowInteractions, List.mem_cons, true_or,
        or_true]) rfl) real
  have bpair := val_lt_of_byteU8PairPull_guarantee r.is_real r.clk_16_24 r.clk_24_32 env
    (byteG.1 _ (by
      change _ ∈ Operations.shallowInteractions
        ([.assert _, .interact _, .interact _, .interact _, .interact _, .assert _, .assert _,
          .assert _, .interact _, .interact _, .interact _, .interact _] : Operations (ZMod p))
      simp only [circuit_norm, Operations.shallowInteractions, List.mem_cons, true_or,
        or_true]) rfl) real
  have bdlow := val_lt_of_byteRangePull_guarantee r.is_real
    r.access.access_timestamp.diff_low_limb env
    (byteG.1 _ (by
      change _ ∈ Operations.shallowInteractions
        ([.assert _, .interact _, .interact _, .interact _, .interact _, .assert _, .assert _,
          .assert _, .interact _, .interact _, .interact _, .interact _] : Operations (ZMod p))
      simp only [circuit_norm, Operations.shallowInteractions, List.mem_cons, true_or,
        or_true]) rfl) real
  have bdhigh := val_lt_of_byteU8PairPull_guarantee r.is_real
    r.access.access_timestamp.diff_high_limb 0 env
    (byteG.1 _ (by
      change _ ∈ Operations.shallowInteractions
        ([.assert _, .interact _, .interact _, .interact _, .interact _, .assert _, .assert _,
          .assert _, .interact _, .interact _, .interact _, .interact _] : Operations (ZMod p))
      simp only [circuit_norm, Operations.shallowInteractions, List.mem_cons, true_or,
        or_true]) rfl) real
  exact ⟨b016, b3248, bpair.1, bpair.2, bdlow, bdhigh.1⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- **The assert half of one active MemoryBump row's evidence**, over an abstract row variable: the
three `is_real`-gated timestamp-comparison identities.  All three memberships are read off the one
closed-form shallow-constraint list (`memoryBumpMain_shallowConstraints`), so the circuit is
unfolded once for the whole declaration instead of once per assert. -/
private theorem memoryBump_assertEvidence_of_env
    (r : Var MemoryBumpChip.Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p))
    (shallow : ConstraintsHold.Shallow env ((MemoryBumpChip.main r).operations offset))
    (real : Expression.eval env r.is_real = 1) :
    (Expression.eval env r.access.access_timestamp.compare_low = 0 ∨
      Expression.eval env r.access.access_timestamp.compare_low = 1) ∧
    Expression.eval env r.access.access_timestamp.compare_low *
      (Expression.eval env r.clk_24_32 + Expression.eval env r.clk_32_48 * 256 -
        Expression.eval env r.access.access_timestamp.prev_high) = 0 ∧
    Expression.eval env r.access.access_timestamp.compare_low *
        (Expression.eval env r.clk_0_16 + Expression.eval env r.clk_16_24 * 65536)
      + (1 - Expression.eval env r.access.access_timestamp.compare_low) *
        (Expression.eval env r.clk_24_32 + Expression.eval env r.clk_32_48 * 256)
      - (Expression.eval env r.access.access_timestamp.compare_low *
          Expression.eval env r.access.access_timestamp.prev_low
        + (1 - Expression.eval env r.access.access_timestamp.compare_low) *
          Expression.eval env r.access.access_timestamp.prev_high)
      - 1
      = Expression.eval env r.access.access_timestamp.diff_low_limb
        + Expression.eval env r.access.access_timestamp.diff_high_limb * 65536 := by
  have allShallow := (constraintsHold_shallow_iff_forall_mem.mp shallow).1
  rw [memoryBumpMain_shallowConstraints] at allShallow
  have a_cl := allShallow _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have a_hieq := allShallow _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have a_diff := allShallow _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))
  clear allShallow shallow
  -- Deliberately **not** `circuit_norm`: that set reaches the nested `MemoryAccessCols`
  -- projections through `ProvableStruct.componentsToElements` and blows the `whnf` budget on a
  -- three-node expression tree.  Only the `Expression.eval` recursion is wanted here.
  simp only [eval_sub, Expression.eval] at a_cl a_hieq a_diff
  rw [real, one_mul] at a_cl a_hieq a_diff
  exact ⟨bool_of_mul_pred a_cl, a_hieq, by linear_combination a_diff⟩

/-- **The in-circuit evidence of one active MemoryBump row**, over an abstract row variable: the
four refreshed-clock limb ranges, the difference limb ranges, and the three gated comparison
identities.  The received facts (the pulled record's `isU64`/`ClkBound`) are deliberately absent,
so no memory-channel guarantee is consumed. -/
private theorem memoryBump_evidence_of_env
    (r : Var MemoryBumpChip.Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p))
    (shallow : ConstraintsHold.Shallow env ((MemoryBumpChip.main r).operations offset))
    (byteG : ((MemoryBumpChip.main r).operations offset).ChannelGuarantees
      byteChannel.toRaw env)
    (real : Expression.eval env r.is_real = 1) :
    (Expression.eval env r.clk_0_16).val < 2 ^ 16 ∧
    (Expression.eval env r.clk_32_48).val < 2 ^ 16 ∧
    (Expression.eval env r.clk_16_24).val < 2 ^ 8 ∧
    (Expression.eval env r.clk_24_32).val < 2 ^ 8 ∧
    (Expression.eval env r.access.access_timestamp.compare_low = 0 ∨
      Expression.eval env r.access.access_timestamp.compare_low = 1) ∧
    Expression.eval env r.access.access_timestamp.compare_low *
      (Expression.eval env r.clk_24_32 + Expression.eval env r.clk_32_48 * 256 -
        Expression.eval env r.access.access_timestamp.prev_high) = 0 ∧
    Expression.eval env r.access.access_timestamp.compare_low *
        (Expression.eval env r.clk_0_16 + Expression.eval env r.clk_16_24 * 65536)
      + (1 - Expression.eval env r.access.access_timestamp.compare_low) *
        (Expression.eval env r.clk_24_32 + Expression.eval env r.clk_32_48 * 256)
      - (Expression.eval env r.access.access_timestamp.compare_low *
          Expression.eval env r.access.access_timestamp.prev_low
        + (1 - Expression.eval env r.access.access_timestamp.compare_low) *
          Expression.eval env r.access.access_timestamp.prev_high)
      - 1
      = Expression.eval env r.access.access_timestamp.diff_low_limb
        + Expression.eval env r.access.access_timestamp.diff_high_limb * 65536 ∧
    (Expression.eval env r.access.access_timestamp.diff_low_limb).val < 2 ^ 16 ∧
    (Expression.eval env r.access.access_timestamp.diff_high_limb).val < 2 ^ 8 := by
  obtain ⟨b016, b3248, b1624, b2432, bdlow, bdhigh⟩ :=
    memoryBump_byteEvidence_of_env r offset env byteG real
  obtain ⟨a_cl, a_hieq, a_diff⟩ := memoryBump_assertEvidence_of_env r offset env shallow real
  exact ⟨b016, b3248, b1624, b2432, a_cl, a_hieq, a_diff, bdlow, bdhigh⟩

/-- The in-circuit evidence of one active MemoryBump row, decoded onto the semantic row: the
table-level form of `memoryBump_evidence_of_env`, crossing every cell through the fully projected
closed form `memoryBumpRow_closedForm` of `Soundness/BumpDecode.lean` — a rewrite, never a
unification, so the decoded row's `valueFromOffset` body is never normalised. -/
theorem memoryBump_evidence_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = { circuit := MemoryBumpChip.circuit, Assumptions := (MemoryBumpChip.circuit).Assumptions, generation := MemoryBumpChip.generation })
    (constraints : table.Constraints) (byte : table.ChannelGuarantees byteChannel.toRaw)
    {row : Array (ZMod p)} (tableMem : row ∈ table.table)
    (real : (memoryBumpRow data row).is_real = 1) :
    (memoryBumpRow data row).clk_0_16.val < 2 ^ 16 ∧
    (memoryBumpRow data row).clk_32_48.val < 2 ^ 16 ∧
    (memoryBumpRow data row).clk_16_24.val < 2 ^ 8 ∧
    (memoryBumpRow data row).clk_24_32.val < 2 ^ 8 ∧
    ((memoryBumpRow data row).access.access_timestamp.compare_low = 0 ∨
      (memoryBumpRow data row).access.access_timestamp.compare_low = 1) ∧
    (memoryBumpRow data row).access.access_timestamp.compare_low *
      ((memoryBumpRow data row).clk_24_32 +
        (memoryBumpRow data row).clk_32_48 * 256 -
        (memoryBumpRow data row).access.access_timestamp.prev_high) = 0 ∧
    (memoryBumpRow data row).access.access_timestamp.compare_low *
        ((memoryBumpRow data row).clk_0_16 +
          (memoryBumpRow data row).clk_16_24 * 65536)
      + (1 - (memoryBumpRow data row).access.access_timestamp.compare_low) *
        ((memoryBumpRow data row).clk_24_32 +
          (memoryBumpRow data row).clk_32_48 * 256)
      - ((memoryBumpRow data row).access.access_timestamp.compare_low *
          (memoryBumpRow data row).access.access_timestamp.prev_low
        + (1 -
            (memoryBumpRow data row).access.access_timestamp.compare_low) *
          (memoryBumpRow data row).access.access_timestamp.prev_high)
      - 1
      = (memoryBumpRow data row).access.access_timestamp.diff_low_limb
        + (memoryBumpRow data row).access.access_timestamp.diff_high_limb
          * 65536 ∧
    (memoryBumpRow data row).access.access_timestamp.diff_low_limb.val
      < 2 ^ 16 ∧
    (memoryBumpRow data row).access.access_timestamp.diff_high_limb.val
      < 2 ^ 8 := by
  have cells : memoryBumpRow data row = memoryBumpRow table.data row :=
    ProvableType.valueFromOffset_congr _ _ (fun _ _ => rfl)
  rw [cells] at real ⊢
  have rowConstraints := constraints row tableMem
  rw [component] at rowConstraints
  have shallow := shallowConstraints_of_componentConstraints MemoryBumpChip.circuit
    (Environment.fromArray row table.data) rowConstraints
  have byteG : ((MemoryBumpChip.main (varFromOffset MemoryBumpChip.Inputs 0 :
      Var MemoryBumpChip.Inputs (ZMod p))).operations
        (size MemoryBumpChip.Inputs)).ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray row table.data) := by
    have h := byte row tableMem
    rw [Component.channelGuarantees_iff, component,
      Component.rowOperations] at h
    exact h
  have realEnv : Expression.eval (Environment.fromArray row table.data)
      ((varFromOffset MemoryBumpChip.Inputs 0 : Var MemoryBumpChip.Inputs (ZMod p)).is_real)
      = 1 := by
    -- `simp only` (not `rwa`): the closing `assumption` of `rwa` would unify the rewritten
    -- hypothesis against every context entry, including the circuit-shaped `shallow`/`byteG`.
    simp only [memoryBumpRow_closedForm] at real
    exact real
  have core := memoryBump_evidence_of_env (varFromOffset MemoryBumpChip.Inputs 0)
    (size MemoryBumpChip.Inputs) (Environment.fromArray row table.data) shallow byteG realEnv
  -- `simp only` (not `rw`): it iota-reduces the rewritten structure literal's projections on the
  -- spot, so `exact core` matches syntactically.  A bare `rw` leaves `(⟨…⟩ : Inputs _).clk_0_16`
  -- standing and hands the reduction to unification, which blows the budget.
  simp only [memoryBumpRow_closedForm]
  exact core

omit [Fact (2 ^ 17 < p)] in
/-- The legacy ensemble specialization of the table-local refresh evidence. -/
theorem memoryBump_evidence
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    {row : Array (ZMod p)} (tableMem : row ∈ (memoryBumpTable witness).table)
    (real : (memoryBumpRow witness.data row).is_real = 1) :
    (memoryBumpRow witness.data row).clk_0_16.val < 2 ^ 16 ∧
    (memoryBumpRow witness.data row).clk_32_48.val < 2 ^ 16 ∧
    (memoryBumpRow witness.data row).clk_16_24.val < 2 ^ 8 ∧
    (memoryBumpRow witness.data row).clk_24_32.val < 2 ^ 8 ∧
    ((memoryBumpRow witness.data row).access.access_timestamp.compare_low = 0 ∨
      (memoryBumpRow witness.data row).access.access_timestamp.compare_low = 1) ∧
    (memoryBumpRow witness.data row).access.access_timestamp.compare_low *
      ((memoryBumpRow witness.data row).clk_24_32 +
        (memoryBumpRow witness.data row).clk_32_48 * 256 -
        (memoryBumpRow witness.data row).access.access_timestamp.prev_high) = 0 ∧
    (memoryBumpRow witness.data row).access.access_timestamp.compare_low *
        ((memoryBumpRow witness.data row).clk_0_16 +
          (memoryBumpRow witness.data row).clk_16_24 * 65536)
      + (1 - (memoryBumpRow witness.data row).access.access_timestamp.compare_low) *
        ((memoryBumpRow witness.data row).clk_24_32 +
          (memoryBumpRow witness.data row).clk_32_48 * 256)
      - ((memoryBumpRow witness.data row).access.access_timestamp.compare_low *
          (memoryBumpRow witness.data row).access.access_timestamp.prev_low
        + (1 -
            (memoryBumpRow witness.data row).access.access_timestamp.compare_low) *
          (memoryBumpRow witness.data row).access.access_timestamp.prev_high)
      - 1
      = (memoryBumpRow witness.data row).access.access_timestamp.diff_low_limb
        + (memoryBumpRow witness.data row).access.access_timestamp.diff_high_limb
          * 65536 ∧
    (memoryBumpRow witness.data row).access.access_timestamp.diff_low_limb.val
      < 2 ^ 16 ∧
    (memoryBumpRow witness.data row).access.access_timestamp.diff_high_limb.val
      < 2 ^ 8 := by
  have member := List.getElem_mem (memoryBumpIndex_lt_tablesLength witness)
  exact memoryBump_evidence_of_component _ witness.data (memoryBumpTable_component witness)
    (constraints _ member) ((sp1_finishedChannel_guarantees witness constraints balanced).2 _ member).1 tableMem real

omit [Fact (2 ^ 17 < p)] in
/-- The `2^8` limb scale round-trips through `ZMod.val`.  Extracted from the two refresh consumers
below: proved here against a two-hypothesis context, it never re-runs `omega` against their decoded
row bounds. -/
private lemma bump_val256 : ((256 : ZMod p)).val = 256 := by
  have hp := Fact.out (p := 2 ^ 25 < p)
  rw [show ((256 : ZMod p)) = ((256 : ℕ) : ZMod p) by norm_cast,
    ZMod.val_natCast_of_lt (by omega)]

omit [Fact (2 ^ 17 < p)] in
/-- The `2^16` limb scale round-trips through `ZMod.val` (companion of `bump_val256`). -/
private lemma bump_val65536 : ((65536 : ZMod p)).val = 65536 := by
  have hp := Fact.out (p := 2 ^ 25 < p)
  rw [show ((65536 : ZMod p)) = ((65536 : ℕ) : ZMod p) by norm_cast,
    ZMod.val_natCast_of_lt (by omega)]

/-- The refreshed push of an active MemoryBump row carries canonical clock limbs: both the
recombined low clock (`ClkBound`) and the recombined high clock are genuine 24-bit values. -/
theorem memoryBump_pushedMessage_clkFacts_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = { circuit := MemoryBumpChip.circuit, Assumptions := (MemoryBumpChip.circuit).Assumptions, generation := MemoryBumpChip.generation })
    (constraints : table.Constraints) (byte : table.ChannelGuarantees byteChannel.toRaw)
    {row : Array (ZMod p)} (tableMem : row ∈ table.table)
    (real : (memoryBumpRow data row).is_real = 1) :
      SP1Clean.Channels.MemoryMsg.ClkBound
        (MemoryBumpChip.pushedMessage (memoryBumpRow data row)) ∧
      (MemoryBumpChip.pushedMessage
        (memoryBumpRow data row)).clk_high.val < 2 ^ 24 := by
  obtain ⟨h016, h3248, h1624, h2432, -, -, -, -, -⟩ :=
    memoryBump_evidence_of_component table data component constraints byte tableMem real
  have hp := Fact.out (p := 2 ^ 25 < p)
  have v256 : ((256 : ZMod p)).val = 256 := bump_val256
  have v65536 : ((65536 : ZMod p)).val = 65536 := bump_val65536
  constructor
  · show ((memoryBumpRow data row).clk_0_16 +
      (memoryBumpRow data row).clk_16_24 * 65536).val < 2 ^ 24
    rw [val_recombine v65536 (by omega)]
    omega
  · show ((memoryBumpRow data row).clk_24_32 +
      (memoryBumpRow data row).clk_32_48 * 256).val < 2 ^ 24
    rw [val_recombine v256 (by omega)]
    omega

omit [Fact (2 ^ 17 < p)] in
/-- The legacy ensemble specialization of the table-local refresh theorem. -/
theorem memoryBump_pushedMessage_clkFacts
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ row ∈ realMemoryBumpRows witness,
      SP1Clean.Channels.MemoryMsg.ClkBound
        (MemoryBumpChip.pushedMessage (memoryBumpRow witness.data row)) ∧
      (MemoryBumpChip.pushedMessage
        (memoryBumpRow witness.data row)).clk_high.val < 2 ^ 24 := by
  intro row rowMem
  obtain ⟨tableMem, real⟩ := mem_realMemoryBumpRows witness rowMem
  have member := List.getElem_mem (memoryBumpIndex_lt_tablesLength witness)
  exact memoryBump_pushedMessage_clkFacts_of_component _ witness.data (memoryBumpTable_component witness)
    (constraints _ member) ((sp1_finishedChannel_guarantees witness constraints balanced).2 _ member).1 tableMem real

omit [Fact (2 ^ 17 < p)] in
/-- **The pure-arithmetic core of the refresh's strict time increase**, over abstract field
scalars: the two received 24-bit bounds on the pulled limbs, the four refreshed-limb ranges, the
two difference-limb ranges and the three `compare_low`-selected identities force the ℕ-decoded
clock to increase.  Stated away from the decoded row (`docs/agents/proof-patterns.md`) so the
`ZMod.val` lifting and its two `omega` closers never run against a decoded-row context. -/
private lemma bump_clkNat_lt
    {ph pl cl16 c1624 c2432 c3248 clow dlow dhigh : ZMod p}
    (h016 : cl16.val < 2 ^ 16) (h3248 : c3248.val < 2 ^ 16)
    (h1624 : c1624.val < 2 ^ 8) (h2432 : c2432.val < 2 ^ 8)
    (hcl : clow = 0 ∨ clow = 1)
    (hhieq : clow * (c2432 + c3248 * 256 - ph) = 0)
    (hdiff : clow * (cl16 + c1624 * 65536) + (1 - clow) * (c2432 + c3248 * 256)
        - (clow * pl + (1 - clow) * ph) - 1
      = dlow + dhigh * 65536)
    (hdlow : dlow.val < 2 ^ 16) (hdhigh : dhigh.val < 2 ^ 8)
    (hPrevLow : pl.val < 2 ^ 24) (hPrevHigh : ph.val < 2 ^ 24) :
    Semantics.clkNat ph pl <
      Semantics.clkNat (c2432 + c3248 * 256) (cl16 + c1624 * 65536) := by
  have hp := Fact.out (p := 2 ^ 25 < p)
  have : Fact (1 < p) := ⟨by omega⟩
  have v256 : ((256 : ZMod p)).val = 256 := bump_val256
  have v65536 : ((65536 : ZMod p)).val = 65536 := bump_val65536
  have hPushHigh : (c2432 + c3248 * 256).val = c2432.val + c3248.val * 256 :=
    val_recombine v256 (by omega)
  have hPushLow : (cl16 + c1624 * 65536).val = cl16.val + c1624.val * 65536 :=
    val_recombine v65536 (by omega)
  have hDiffVal : (dlow + dhigh * 65536).val = dlow.val + dhigh.val * 65536 :=
    val_recombine v65536 (by omega)
  -- The shared `x = y + 1 + diff` lift: both branches differ only in which limb it applies to.
  have lift : ∀ x y : ZMod p, y.val < 2 ^ 24 →
      x = y + 1 + (dlow + dhigh * 65536) →
      x.val = y.val + 1 + (dlow.val + dhigh.val * 65536) := by
    intro x y hy hx
    rw [hx, ← hDiffVal, ZMod.val_add_of_lt, ZMod.val_add_of_lt]
    · rw [ZMod.val_one]
    · rw [ZMod.val_one]
      omega
    · rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one, hDiffVal]
      omega
  unfold Semantics.clkNat
  rcases hcl with hcl0 | hcl1
  · -- `compare_low = 0`: the high-limb comparison `high' = prev_high + 1 + diff`
    rw [hcl0] at hdiff
    have hlift := lift (c2432 + c3248 * 256) ph hPrevHigh (by linear_combination hdiff)
    omega
  · -- `compare_low = 1`: equal highs, `low' = prev_low + 1 + diff`
    rw [hcl1, one_mul, sub_eq_zero] at hhieq
    rw [hcl1] at hdiff
    have hlift := lift (cl16 + c1624 * 65536) pl hPrevLow (by linear_combination hdiff)
    rw [hhieq]
    omega

/-- **The refresh shape of an active MemoryBump row.**  Given the two received bounds on the
pulled record — its bus `ClkBound` and a 24-bit high limb, both matched at the capstone from the
produced side of the widened memory balance — the row's pulled and pushed records form a genuine
`IsRefresh`: same location and value, and a strict ℕ-time increase from the in-circuit
`compare_low`-selected difference evidence (`bump_clkNat_lt`). -/
theorem memoryBump_isRefresh_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = { circuit := MemoryBumpChip.circuit, Assumptions := (MemoryBumpChip.circuit).Assumptions, generation := MemoryBumpChip.generation })
    (constraints : table.Constraints) (byte : table.ChannelGuarantees byteChannel.toRaw)
    {row : Array (ZMod p)} (tableMem : row ∈ table.table)
    (real : (memoryBumpRow data row).is_real = 1) :
      SP1Clean.Channels.MemoryMsg.ClkBound
        (MemoryBumpChip.pulledMessage (memoryBumpRow data row)) →
      (MemoryBumpChip.pulledMessage
        (memoryBumpRow data row)).clk_high.val < 2 ^ 24 →
      RefreshElimination.IsRefresh
        (fun m : MemoryMsg (ZMod p) => (Semantics.MemoryMsg.locOf m, m.value))
        Semantics.MemoryMsg.timeNat
        (MemoryBumpChip.pulledMessage (memoryBumpRow data row),
         MemoryBumpChip.pushedMessage (memoryBumpRow data row)) := by
  intro hClk hHigh
  obtain ⟨h016, h3248, h1624, h2432, hcl, hhieq, hdiff, hdlow, hdhigh⟩ :=
    memoryBump_evidence_of_component table data component constraints byte tableMem real
  -- Make the decoded row opaque before the definitional crossings below (the `set`-free form of
  -- `docs/agents/proof-patterns.md`'s opacity device).
  obtain ⟨r, hr⟩ : ∃ r, memoryBumpRow data row = r := ⟨_, rfl⟩
  rw [hr] at h016 h3248 h1624 h2432 hcl hhieq hdiff hdlow hdhigh hClk hHigh ⊢
  clear hr
  refine ⟨rfl, ?_⟩
  -- `timeNat`/`clkNat` and the two message projections are definitional; stage the crossing so
  -- neither `show` has to reduce more than one layer.
  show Semantics.MemoryMsg.timeNat (MemoryBumpChip.pulledMessage r) <
    Semantics.MemoryMsg.timeNat (MemoryBumpChip.pushedMessage r)
  show Semantics.clkNat r.access.access_timestamp.prev_high r.access.access_timestamp.prev_low <
    Semantics.clkNat (r.clk_24_32 + r.clk_32_48 * 256) (r.clk_0_16 + r.clk_16_24 * 65536)
  exact bump_clkNat_lt h016 h3248 h1624 h2432 hcl hhieq hdiff hdlow hdhigh hClk hHigh

omit [Fact (2 ^ 17 < p)] in
/-- The legacy ensemble specialization of the table-local refresh theorem. -/
theorem memoryBump_isRefresh
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ row ∈ realMemoryBumpRows witness,
      SP1Clean.Channels.MemoryMsg.ClkBound
        (MemoryBumpChip.pulledMessage (memoryBumpRow witness.data row)) →
      (MemoryBumpChip.pulledMessage
        (memoryBumpRow witness.data row)).clk_high.val < 2 ^ 24 →
      RefreshElimination.IsRefresh
        (fun m : MemoryMsg (ZMod p) => (Semantics.MemoryMsg.locOf m, m.value))
        Semantics.MemoryMsg.timeNat
        (MemoryBumpChip.pulledMessage (memoryBumpRow witness.data row),
         MemoryBumpChip.pushedMessage (memoryBumpRow witness.data row)) := by
  intro row rowMem
  obtain ⟨tableMem, real⟩ := mem_realMemoryBumpRows witness rowMem
  have member := List.getElem_mem (memoryBumpIndex_lt_tablesLength witness)
  exact memoryBump_isRefresh_of_component _ witness.data (memoryBumpTable_component witness)
    (constraints _ member) ((sp1_finishedChannel_guarantees witness constraints balanced).2 _ member).1 tableMem real

end BumpRefresh

omit [Fact (2 ^ 17 < p)] in
/-- All 25 registered ordinary chips provide their local grounding contract. -/
theorem supportedChip_groundingContracts [Fact (2 ^ 25 < p)] :
    ∀ chip ∈ supportedChips (p := p), ChipGroundingContracts chip := by
  intro chip member
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
  cases id with
  | add => exact addChip_groundingContracts
  | addi => exact addiChip_groundingContracts
  | addw => exact addwChip_groundingContracts
  | sub => exact subChip_groundingContracts
  | subw => exact subwChip_groundingContracts
  | bitwise => exact bitwiseChip_groundingContracts
  | lt => exact ltChip_groundingContracts
  | shiftLeft => exact shiftLeftChip_groundingContracts
  | shiftRight => exact shiftRightChip_groundingContracts
  | mul => exact mulChip_groundingContracts
  | divRem => exact divRemChip_groundingContracts
  | jal => exact jalChip_groundingContracts
  | jalr => exact jalrChip_groundingContracts
  | branch => exact branchChip_groundingContracts
  | uType => exact uTypeChip_groundingContracts
  | loadByte => exact loadByteChip_groundingContracts
  | loadHalf => exact loadHalfChip_groundingContracts
  | loadWord => exact loadWordChip_groundingContracts
  | loadDouble => exact loadDoubleChip_groundingContracts
  | loadX0 => exact loadX0Chip_groundingContracts
  | storeByte => exact storeByteChip_groundingContracts
  | storeHalf => exact storeHalfChip_groundingContracts
  | storeWord => exact storeWordChip_groundingContracts
  | storeDouble => exact storeDoubleChip_groundingContracts
  | aluX0 => exact aluX0Chip_groundingContracts

end SP1Clean.Soundness
