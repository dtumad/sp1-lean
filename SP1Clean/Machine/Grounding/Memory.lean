module

public import SP1Clean.Machine.Grounding.MemorySlots
import ToClean.Gadgets.Equality
import SP1Clean.Soundness.TypedTimeContracts

/-! # Timed wiring for loads and stores

Loads preserve their RAM cell. Stores supply a checked byte update and
preserve the other cells. Both families reuse the same register slots
as ordinary instructions and keep the physical interaction order.
-/

public section

open Clean

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Semantics
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Channels (StateMsg MemoryMsg memoryChannel byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

section MemoryShape

variable [Fact (2 ^ 25 < p)]

/-- A load reads the prior RAM value and posts the same full cell one tick later. -/
private theorem ramReadBack {view : Trace.RowView (ZMod p)} {access : Trace.RamAccessView (ZMod p)}
    {rf : Semantics.RowFacts p} (bounds : ViewClockBounds view)
    (state : rf.statePull = statePullOfView view) (isRam : RamAccessIsRam access)
    (unchanged : access.newValue = access.priorValue) (readOnly : view.commit.memWrite = none)
    (prior : (ramPriorMessage access, StateMsg.timeNat rf.statePull) ∈ rf.memPulls) :
    ClassifiedPush view rf (ramPushMessage view access) := by
  have time := timeNat_ramPushMessage bounds access
  rw [← state] at time
  refine Or.inl ⟨_, prior, ?_, ?_, by omega, by omega, fun _ _ => readOnly⟩
  · rw [locOf_ramPushMessage view access isRam, locOf_ramPriorMessage access isRam]
  · simpa only [ramPushMessage, ramPriorMessage] using unchanged

/-! ## Shared load/store wiring -/

/-- Wiring for a register-writing load with one unchanged RAM-cell read-back. The generic RAM push
is classified as a pre-effect read-back at `+1`; the source-B read-back and destination write use
the ordinary I-type `+3`/`+4` slots. -/
private theorem rowWiring_loadRam {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.regWrite)
    (imm_c_eq : view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam access)
    (unchanged : access.newValue = access.priorValue)
    (opa_lt : view.adapter.op_a.val < 32)
    (write_isU64 : Word.isU64 view.rdWrite)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3,
       rtypeWriteMessage view]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    rw [pulls_eq] at hmp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    rcases hmp with rfl | rfl | rfl <;> rfl
  opA_pull := by
    intro index indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opB_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opC_pull := by
    intro _ immediate _
    rw [imm_c_eq] at immediate
    exact absurd immediate one_ne_zero
  write_push := by
    intro _ index indexEq
    refine ⟨rtypeWriteMessage view, ?_, ?_, rfl⟩
    · rw [pushes_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  push_classified := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · refine ramReadBack bounds statePull_eq isRam unchanged (by rw [commit_eq]; rfl) ?_
      rw [pulls_eq]
      exact List.mem_cons_self
    · refine ClassifiedPush.readBack bounds statePull_eq val_3_zmod_p (by decide) ?_ ?_
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro _ _
        rw [commit_eq]
        rfl
    · exact ClassifiedPush.write bounds statePull_eq (by rw [commit_eq]; rfl) opa_lt write_isU64
  push_clkBound := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  ram_frame := by
    intro program state state' effect _ cell value _ prior
    rw [locContent_ram_congr (effect.mem.1 (by rw [commit_eq]; rfl)) cell]
    exact prior

/-- Wiring for LoadX0: the RAM cell and both register operands are read back unchanged, and the
architectural row commits neither a register write nor a memory write. -/
private theorem rowWiring_immutableLoadRam {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.noWrite)
    (imm_c_eq : view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam access)
    (unchanged : access.newValue = access.priorValue)
    (opa_lt : view.adapter.op_a.val < 32)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    rw [pulls_eq] at hmp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    rcases hmp with rfl | rfl | rfl <;> rfl
  opA_pull := by
    intro index indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opB_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opC_pull := by
    intro _ immediate _
    rw [imm_c_eq] at immediate
    exact absurd immediate one_ne_zero
  write_push := by
    intro writes
    rw [commit_eq] at writes
    exact Bool.noConfusion writes
  push_classified := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · refine ramReadBack bounds statePull_eq isRam unchanged (by rw [commit_eq]; rfl) ?_
      rw [pulls_eq]
      exact List.mem_cons_self
    · refine ClassifiedPush.preserveA bounds statePull_eq (by rw [commit_eq]; rfl) opa_lt ?_
      rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · refine ClassifiedPush.readBack bounds statePull_eq val_3_zmod_p (by decide) ?_ ?_
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro _ _
        rw [commit_eq]
        rfl
  push_clkBound := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  ram_frame := by
    intro program state state' effect _ cell value _ prior
    rw [locContent_ram_congr (effect.mem.1 (by rw [commit_eq]; rfl)) cell]
    exact prior

/-- Wiring for a store: both register accesses are immutable read-backs, while the RAM push is the
authenticated full-cell image of the committed byte-addressed store. -/
private theorem rowWiring_storeRam {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    {write : Trace.MemWrite (ZMod p)}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.store write)
    (imm_c_eq : view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam access)
    (inCell : write.InCell (ramCellOfAccess access))
    (update : RamCellUpdate write (ramCellOfAccess access)
      (Word.toBitVec64 access.priorValue) (Word.toBitVec64 access.newValue))
    (opa_lt : view.adapter.op_a.val < 32)
    (opb_lt : view.adapter.op_b[0].val < 32)
    (new_isU64 : Word.isU64 access.newValue)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    rw [pulls_eq] at hmp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    rcases hmp with rfl | rfl | rfl <;> rfl
  opA_pull := by
    intro index indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opB_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opC_pull := by
    intro _ immediate _
    rw [imm_c_eq] at immediate
    exact absurd immediate one_ne_zero
  write_push := by
    intro writes
    rw [commit_eq] at writes
    exact Bool.noConfusion writes
  push_classified := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      refine ⟨ramCellOfAccess access, ?_, locOf_ramPushMessage view access isRam, ?_, ?_⟩
      · simpa only [MemoryMsg.isU64, ramPushMessage] using new_isU64
      · rw [timeNat_ramPushMessage bounds access, ← statePull_eq]
      · intro program state state' effect pulls
        apply ramCellPost_of_update effect (by rw [commit_eq]; rfl) pulls ?_ update
        refine ⟨(ramPriorMessage access, StateMsg.timeNat rf.statePull), ?_,
          locOf_ramPriorMessage access isRam, rfl⟩
        rw [pulls_eq]
        exact List.mem_cons_self
    · refine ClassifiedPush.preserveA bounds statePull_eq (by rw [commit_eq]; rfl) opa_lt ?_
      rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · refine ClassifiedPush.readBack bounds statePull_eq val_3_zmod_p (by decide) ?_ ?_
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro cell ram
        rw [MemoryMsg.locOf_register _ _ (registerIndexCast _ opb_lt) rfl rfl] at ram
        contradiction
  push_clkBound := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  ram_frame := by
    intro program state state' effect pulls cell value pushValues prior
    apply ramFrame_of_update effect (by rw [commit_eq]; rfl) pulls ?_ ?_ inCell update
      cell value pushValues prior
    · refine ⟨(ramPriorMessage access, StateMsg.timeNat rf.statePull), ?_,
        locOf_ramPriorMessage access isRam, rfl⟩
      rw [pulls_eq]
      exact List.mem_cons_self
    · refine ⟨ramPushMessage view access, ?_,
        locOf_ramPushMessage view access isRam, rfl⟩
      rw [pushes_eq]
      exact List.mem_cons_self

/-- Specialize the shared load wiring to an authenticated decoded-row interaction shape. -/
theorem rowWiring_loadRam_of_shape {chip : SupportedChip p}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (commit_eq :
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite)
    (imm_c_eq : (decoded.toChipRow data).view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (unchanged :
      (shape.access decoded data).newValue = (shape.access decoded data).priorValue)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (write_isU64 : Word.isU64 (decoded.toChipRow data).view.rdWrite) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  refine rowWiring_loadRam bounds commit_eq imm_c_eq isRam unchanged opa_lt write_isU64
    rfl rfl ?_ ?_
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
      consumedMemoryMessages_eq_of_loadShape shape decoded data hchip real]
    simp only [List.map_cons, List.map_nil, DecodedInstructionRow.ordinaryRowFacts_statePull]
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes,
      producedMemoryMessages_eq_of_loadShape shape decoded data hchip real]

/-- Specialize the shared LoadX0 wiring to an authenticated immutable RAM interaction shape. -/
theorem rowWiring_immutableLoadRam_of_shape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (commit_eq :
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.noWrite)
    (imm_c_eq : (decoded.toChipRow data).view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (unchanged :
      (shape.access decoded data).newValue = (shape.access decoded data).priorValue)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  refine rowWiring_immutableLoadRam bounds commit_eq imm_c_eq isRam unchanged opa_lt
    rfl rfl ?_ ?_
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
      consumedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]
    simp only [List.map_cons, List.map_nil, DecodedInstructionRow.ordinaryRowFacts_statePull]
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes,
      producedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]

/-- Specialize the shared genuine-store wiring to an authenticated decoded-row interaction shape. -/
theorem rowWiring_storeRam_of_shape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (write : Trace.MemWrite (ZMod p))
    (commit_eq :
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.store write)
    (imm_c_eq : (decoded.toChipRow data).view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (inCell : write.InCell (ramCellOfAccess (shape.access decoded data)))
    (update : RamCellUpdate write (ramCellOfAccess (shape.access decoded data))
      (Word.toBitVec64 (shape.access decoded data).priorValue)
      (Word.toBitVec64 (shape.access decoded data).newValue))
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : (decoded.toChipRow data).view.adapter.op_b[0].val < 32)
    (new_isU64 : Word.isU64 (shape.access decoded data).newValue) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  refine rowWiring_storeRam bounds commit_eq imm_c_eq isRam inCell update opa_lt opb_lt
    new_isU64 rfl rfl ?_ ?_
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
      consumedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]
    simp only [List.map_cons, List.map_nil, DecodedInstructionRow.ordinaryRowFacts_statePull]
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes,
      producedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]

/-- The three touches of a memory instruction in increasing effect-slot order: RAM at `+1`,
source B at `+3`, and the destination/source-A slot at `+4`. -/
@[expose] def ramItypeTouches (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) (rf : Semantics.RowFacts p)
    (aPush : MemoryMsg (ZMod p)) : List (Touch p) :=
  [((ramPriorMessage access, StateMsg.timeNat rf.statePull),
      ramPushMessage view access),
   ((rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
       StateMsg.timeNat rf.statePull + 3),
      rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3),
   ((rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
       StateMsg.timeNat rf.statePull), aPush)]

/-- Common aligned carrier for all nine Core memory chips.

The caller chooses the `+4` A-slot push (a destination write for ordinary loads, a read-back for
LoadX0/stores) and proves only its register location, time, and clock bound. The RAM and B-slot
facts are shared. -/
private theorem rowAligned_ramItype {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    (aPush : MemoryMsg (ZMod p))
    (bounds : ViewClockBounds view)
    (_real : view.is_real = 1)
    (isRam : RamAccessIsRam access)
    (opa_lt : view.adapter.op_a.val < 32)
    (opb_lt : view.adapter.op_b[0].val < 32)
    (statePull_eq : rf.statePull = statePullOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_perm :
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3,
       aPush].Perm rf.memPushes)
    (aPushLoc : MemoryMsg.locOf aPush =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_a.val))
    (aPushTime : MemoryMsg.timeNat aPush = StateMsg.timeNat rf.statePull + 4)
    (aPushClk : Channels.MemoryMsg.ClkBound aPush)
    (hslots : ∀ tc ∈ ramItypeTouches view access rf aPush,
      Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) :
    AlignsWith (alignedOf rf (ramItypeTouches view access rf aPush)) rf ∧
      (∀ tc ∈ ramItypeTouches view access rf aPush,
        TouchOK (StateMsg.timeNat rf.statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((ramItypeTouches view access rf aPush).filter
          (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ ramItypeTouches view access rf aPush,
        Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ ramItypeTouches view access rf aPush,
        Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  have hidxA := registerIndexCast _ opa_lt
  have hidxB := registerIndexCast _ opb_lt
  have hlocRamPrior := locOf_ramPriorMessage access isRam
  have hlocRamPush := locOf_ramPushMessage view access isRam
  have hlocPriorA : MemoryMsg.locOf
      (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory) =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_a.val) :=
    MemoryMsg.locOf_register _ _ hidxA rfl rfl
  have hlocPriorB : MemoryMsg.locOf
      (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory) =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_b[0].val) :=
    MemoryMsg.locOf_register _ _ hidxB rfl rfl
  have hlocReadB : MemoryMsg.locOf
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3) =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_b[0].val) :=
    MemoryMsg.locOf_register _ _ hidxB rfl rfl
  have tr : MemoryMsg.timeNat (ramPushMessage view access) =
      StateMsg.timeNat rf.statePull + 1 := by
    rw [statePull_eq]
    exact timeNat_ramPushMessage bounds access
  have tb : MemoryMsg.timeNat
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3) =
      StateMsg.timeNat rf.statePull + 3 := by
    rw [statePull_eq]
    exact timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega)
  refine ⟨?_, ?_, ?_, ?_, hslots⟩
  · refine alignsWith_alignedOf_general rf (ramItypeTouches view access rf aPush)
      pushes_perm ?_ ?_ ?_
    · rw [pulls_eq]
      simp only [ramItypeTouches, List.map_cons, List.map_nil]
      exact List.Perm.cons _ (List.Perm.swap _ _ [])
    · intro mp hmp
      rw [pulls_eq] at hmp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
      rcases hmp with rfl | rfl | rfl <;> rfl
    · intro mp hmp
      rw [pulls_eq] at hmp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
      rcases hmp with rfl | rfl | rfl
      · refine ⟨_, List.mem_cons_self, rfl, ?_, ?_⟩
        · exact le_rfl
        · dsimp only
          rw [hlocRamPrior, readWindow_ram]
          simp only [Nat.add_zero]
          exact Nat.le_refl _
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          rfl, ?_, ?_⟩
        · exact le_rfl
        · dsimp only
          rw [hlocPriorA, readWindow_reg]
          omega
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, ?_, ?_⟩
        · dsimp only
          omega
        · dsimp only
          rw [hlocPriorB, readWindow_reg]
  · intro tc htc
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · dsimp only
        rw [hlocRamPush, hlocRamPrior]
      · exact le_rfl
      · dsimp only
        rw [hlocRamPrior, readWindow_ram]
        simp only [Nat.add_zero]
        exact Nat.le_refl _
      · dsimp only
        rw [tr, hlocRamPush, writeOffset_ram]
    · refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, tb⟩⟩
      · dsimp only
        rw [hlocReadB, hlocPriorB]
      · dsimp only
        omega
      · dsimp only
        rw [hlocPriorB, readWindow_reg]
    · refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · dsimp only
        rw [aPushLoc, hlocPriorA]
      · exact le_rfl
      · dsimp only
        rw [hlocPriorA, readWindow_reg]
        omega
      · dsimp only
        rw [aPushTime, aPushLoc, writeOffset_reg]
  · have hpair : List.Pairwise
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        (ramItypeTouches view access rf aPush) := by
      simp only [ramItypeTouches]
      refine List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only
          rw [tr, tb]
          omega
        · dsimp only
          rw [tr, aPushTime]
          omega
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl
        dsimp only
        rw [tb, aPushTime]
        omega
      · intro x hx
        simp only [List.not_mem_nil] at hx
    intro loc
    exact (List.Pairwise.sublist List.filter_sublist hpair).isChain
  · intro tc htc
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact aPushClk

/-- The three independent timestamp facts used by a normal load: its generic RAM reader and the
destination/source-B register readers. -/
@[expose] def LoadMemoryTimestampBounds (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) : Prop :=
  ActiveMemoryTimestampFacts access.compareLow access.prevHigh access.prevLow
      access.diffLow access.diffHigh view.state.clk_high
      (view.state.clk_0_16 + view.state.clk_16_24 * 65536) ∧
    ITypeTimestampBounds view

/-- LoadX0 and stores use the same scalar timestamp facts; their I-type reader merely re-posts A
instead of committing a destination write. -/
abbrev ImmutableRamTimestampBounds (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) : Prop :=
  LoadMemoryTimestampBounds view access

/-- Combine the retained RAM reader and ordinary I-type reader contracts into the timestamp
surface consumed by normal load rows. -/
theorem loadMemoryTimestampBounds_of_contracts {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (ramContract : CircuitRamAccessTimestampContract circuit view
      (fun input output => some (access input output)))
    (itypeContract : CircuitITypeTimestampContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold
      (Environment.fromArray physical data))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    LoadMemoryTimestampBounds
      (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data)))
      (access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data))) := by
  constructor
  · exact ramAccessTimestampFacts_of_contract circuit generation view
      (fun input output => some (access input output)) ramContract data physical
      constraints guarantees _ rfl real
  · exact itypeTimestampBounds_of_contract circuit generation view itypeContract data physical
      guarantees real

/-- Immutable I-type twin of `loadMemoryTimestampBounds_of_contracts`, used by `LoadX0` and all
four stores. -/
theorem immutableRamTimestampBounds_of_contracts {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (ramContract : CircuitRamAccessTimestampContract circuit view
      (fun input output => some (access input output)))
    (itypeContract : CircuitImmutableITypeTimestampContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold
      (Environment.fromArray physical data))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    ImmutableRamTimestampBounds
      (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data)))
      (access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data))) := by
  constructor
  · exact ramAccessTimestampFacts_of_contract circuit generation view
      (fun input output => some (access input output)) ramContract data physical
      constraints guarantees _ rfl real
  · exact immutableItypeTimestampBounds_of_contract circuit generation view itypeContract data physical
      guarantees real

/-- Construct the aligned timed carrier of any exact normal-load row. -/
theorem rowAligned_loadRam_of_shape {chip : SupportedChip p}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (timestamps : LoadMemoryTimestampBounds (decoded.toChipRow data).view
      (shape.access decoded data))
    (isRam : RamAccessIsRam (shape.access decoded data))
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : (decoded.toChipRow data).view.adapter.op_b[0].val < 32) :
    AlignsWith
        (alignedOf (decoded.ordinaryRowFacts data)
          (ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
            (decoded.ordinaryRowFacts data)
            (rtypeWriteMessage (decoded.toChipRow data).view)))
        (decoded.ordinaryRowFacts data) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view),
        TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts data).statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view)).filter
            (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view),
        Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view),
        Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  let view := (decoded.toChipRow data).view
  let access := shape.access decoded data
  let rf := decoded.ordinaryRowFacts data
  have consumed := consumedMemoryMessages_eq_of_loadShape shape decoded data hchip real
  have produced := producedMemoryMessages_eq_of_loadShape shape decoded data hchip real
  obtain ⟨ramTimestamp, timestampA, timestampB⟩ := timestamps
  have hslots : ∀ tc ∈ ramItypeTouches view access rf (rtypeWriteMessage view),
      Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
    intro tc htc hclk hhigh
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact memoryTimeNat_lt_of_memoryAccessFacts
        (ramPriorMessage access) (ramPushMessage view access)
        access.compareLow access.prevHigh access.prevLow access.diffLow access.diffHigh
        view.state.clk_high
        (view.state.clk_0_16 + view.state.clk_16_24 * 65536)
        hclk (by simpa only [ramPriorMessage] using hhigh) ramTimestamp rfl rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampB rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampA rfl rfl rfl
  have hidxA := registerIndexCast _ opa_lt
  refine rowAligned_ramItype (rtypeWriteMessage view) bounds real isRam opa_lt opb_lt
    rfl ?_ ?_ (MemoryMsg.locOf_register _ _ hidxA rfl rfl) ?_ ?_ hslots
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
    rfl
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes, produced]
  · exact timeNat_rtypeWriteMessage bounds
  · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
      (by omega) bounds.clk0 bounds.clk1

/-- Construct the aligned timed carrier shared by LoadX0 and the four stores. -/
theorem rowAligned_immutableRam_of_shape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (timestamps : ImmutableRamTimestampBounds (decoded.toChipRow data).view
      (shape.access decoded data))
    (isRam : RamAccessIsRam (shape.access decoded data))
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : (decoded.toChipRow data).view.adapter.op_b[0].val < 32) :
    AlignsWith
        (alignedOf (decoded.ordinaryRowFacts data)
          (ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
            (decoded.ordinaryRowFacts data)
            (rtypeReadBackMessage (decoded.toChipRow data).view
              (decoded.toChipRow data).view.adapter.op_a
              (decoded.toChipRow data).view.adapter.op_a_memory 4)))
        (decoded.ordinaryRowFacts data) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4),
        TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts data).statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4)).filter
              (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4),
        Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4),
        Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  let view := (decoded.toChipRow data).view
  let access := shape.access decoded data
  let rf := decoded.ordinaryRowFacts data
  let aPush := rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4
  have consumed := consumedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real
  have produced := producedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real
  obtain ⟨ramTimestamp, timestampA, timestampB⟩ := timestamps
  have hslots : ∀ tc ∈ ramItypeTouches view access rf aPush,
      Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
    intro tc htc hclk hhigh
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact memoryTimeNat_lt_of_memoryAccessFacts
        (ramPriorMessage access) (ramPushMessage view access)
        access.compareLow access.prevHigh access.prevLow access.diffLow access.diffHigh
        view.state.clk_high
        (view.state.clk_0_16 + view.state.clk_16_24 * 65536)
        hclk (by simpa only [ramPriorMessage] using hhigh) ramTimestamp rfl rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampB rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampA rfl rfl rfl
  have hidxA := registerIndexCast _ opa_lt
  refine rowAligned_ramItype aPush bounds real isRam opa_lt opb_lt rfl ?_ ?_
    (MemoryMsg.locOf_register _ _ hidxA rfl rfl) ?_ ?_ hslots
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
    rfl
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes, produced]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])
  · exact timeNat_rtypeReadBackMessage bounds _ _ val_4_zmod_p (by omega)
  · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
      (by omega) bounds.clk0 bounds.clk1

/-! ## Concrete Memory interaction shapes -/

/-! ### Per-chip boilerplate macros

The nine memory grounding modules instantiate the same generic transports, so their proof *bodies* are
byte-identical modulo the chip's name. Each macro takes the descriptor root (`loadByte`,
`storeWord`, …) and derives the `…ChipDescriptor_table` / `…Chip_viewOf_decoded` / `…Chip_*_env`
lemma names from it; the irregular LoadByte lemmas (`loadByteViewOf_decoded` and friends, named
before the `…Chip_` convention settled) keep their spelled-out bodies. Macros are not
declarations, so no statement, name, or axiom set moves. -/

/-- Rewrite a chip descriptor's component-level `Assumptions` to its folded row-input form. -/
scoped macro "chipAssumptionsIff " r:ident : tactic => do
  let tbl := Lean.mkIdent (.mkSimple (r.getId.toString ++ "ChipDescriptor_table"))
  `(tactic|
    (rw [$tbl:ident]
     unfold Component.CircuitAssumptions
     rw [$(Lean.mkIdent `circuitRowInputOf_eq_component):ident]
     rfl))

/-- Discharge an interaction-shape bundle's `access_eq` field at a literal chip descriptor. -/
scoped macro "chipShapeAccessEq" : tactic =>
  `(tactic|
    (intro decoded data hchip
     obtain ⟨chip, physical⟩ := decoded
     have hchip' : chip = _ := hchip
     subst hchip'
     rfl))

/-- Transport a chip's environment-level `ViewClockBounds` to the decoded-row boundary. -/
scoped macro "chipViewClockBounds " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vof := Lean.mkIdent (.mkSimple (s ++ "Chip_viewOf_decoded"))
  let bounds := Lean.mkIdent (.mkSimple (s ++ "Chip_viewClockBounds_env"))
  let (decoded, data) := (Lean.mkIdent `decoded, Lean.mkIdent `data)
  let (hchip, guarantees, real) :=
    (Lean.mkIdent `hchip, Lean.mkIdent `guarantees, Lean.mkIdent `real)
  `(tactic|
    (obtain ⟨chip, physical⟩ := $decoded
     have hchip' : chip = _ := $hchip
     subst hchip'
     rw [$tbl:ident] at $guarantees:ident
     rw [$vof:ident] at $real:ident ⊢
     exact $bounds:ident $data physical $guarantees $real))

/-- Transport a chip's environment-level memory timestamp bounds to the decoded-row boundary. -/
scoped macro "chipTimestampBounds " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vof := Lean.mkIdent (.mkSimple (s ++ "Chip_viewOf_decoded"))
  let raof := Lean.mkIdent (.mkSimple (s ++ "Chip_ramAccessOf_decoded"))
  let bounds := Lean.mkIdent (.mkSimple (s ++ "Chip_timestampBounds_env"))
  let (decoded, data, hchip) := (Lean.mkIdent `decoded, Lean.mkIdent `data, Lean.mkIdent `hchip)
  let (constraints, guarantees, real) :=
    (Lean.mkIdent `constraints, Lean.mkIdent `guarantees, Lean.mkIdent `real)
  `(tactic|
    (obtain ⟨chip, physical⟩ := $decoded
     have hchip' : chip = _ := $hchip
     subst hchip'
     rw [$tbl:ident] at $constraints:ident $guarantees:ident
     rw [$vof:ident] at $real:ident ⊢
     rw [$raof:ident]
     exact $bounds:ident $data physical $constraints $guarantees $real))

/-- Transport a chip's environment-level `RamAccessIsRam` to the decoded-row boundary. -/
scoped macro "chipIsRam " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vof := Lean.mkIdent (.mkSimple (s ++ "Chip_viewOf_decoded"))
  let raof := Lean.mkIdent (.mkSimple (s ++ "Chip_ramAccessOf_decoded"))
  let isRam := Lean.mkIdent (.mkSimple (s ++ "Chip_isRam_env"))
  let (decoded, data, hchip) := (Lean.mkIdent `decoded, Lean.mkIdent `data, Lean.mkIdent `hchip)
  let (constraints, real) := (Lean.mkIdent `constraints, Lean.mkIdent `real)
  `(tactic|
    (obtain ⟨chip, physical⟩ := $decoded
     have hchip' : chip = _ := $hchip
     subst hchip'
     rw [$tbl:ident] at $constraints:ident
     rw [$vof:ident] at $real:ident
     rw [$raof:ident]
     exact $isRam:ident $data physical $constraints $real))

/-- Fold a decoded row's view down to the chip's opaque `circuitRowViewOf` projection. -/
scoped macro "chipViewOfDecoded " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vw := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_view"))
  `(tactic|
    (rw [DecodedInstructionRow.toChipRow_view]
     simp only [$tbl:ident, $vw:ident]
     unfold $(Lean.mkIdent `circuitRowViewOf):ident
     rfl))

/-- RAM companion of `chipViewOfDecoded`. -/
scoped macro "chipRamAccessOfDecoded " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let ra := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_ramAccess"))
  `(tactic|
    (unfold $(Lean.mkIdent `decodedRamAccess):ident
     rw [DecodedInstructionRow.toChipRow_ramAccess]
     simp only [$tbl:ident, $ra:ident, Option.getD_some]
     unfold $(Lean.mkIdent `circuitRamAccessOf):ident
     rfl))

/-- Read a chip's `ViewClockBounds` off its retained CPU-state time contract. -/
scoped macro "chipViewClockBoundsEnv " r:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let (circ, rv) := (Lean.mkIdent (ns ++ `circuit), Lean.mkIdent (ns ++ `rowView))
  let generation := Lean.mkIdent (ns ++ `generation)
  let contract := Lean.mkIdent (ns ++ `cpuStateTimeContract)
  let (data, physical) := (Lean.mkIdent `data, Lean.mkIdent `physical)
  let (guarantees, real) := (Lean.mkIdent `guarantees, Lean.mkIdent `real)
  `(tactic|
    (rw [$(Lean.mkIdent `circuitRowViewOf_eq):ident] at $real:ident ⊢
     exact viewClockBounds_of_cpuStateContract $circ $generation $rv $contract $data $physical
       $guarantees $real))

/-- Read a chip's `RamAccessIsRam` off its retained address contract; `sel` is the chip's
`is_real` selector, spelled either as a named projection or as an explicit lambda. -/
scoped macro "chipIsRamEnv " r:ident sel:term : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let generation := Lean.mkIdent (ns ++ `generation)
  let (circ, rv) := (Lean.mkIdent (ns ++ `circuit), Lean.mkIdent (ns ++ `rowView))
  let rav := Lean.mkIdent (ns ++ `ramAccessView)
  let contract := Lean.mkIdent (ns ++ `ramAddressContract)
  let (data, physical) := (Lean.mkIdent `data, Lean.mkIdent `physical)
  let (constraints, real) := (Lean.mkIdent `constraints, Lean.mkIdent `real)
  `(tactic|
    (rw [$(Lean.mkIdent `circuitRowViewOf_eq):ident] at $real:ident
     rw [$(Lean.mkIdent `circuitRamAccessOf_eq):ident]
     exact ramAccessIsRam_of_addressContract $circ $generation
       (fun input cols => some ($rav input cols))
       $sel $contract $data $physical $constraints
       (by simpa only [$rv:ident] using $real) _ rfl))

/-- Discharge a normal load's `Assumptions` from its folded base/immediate/RAM premises. -/
scoped macro "chipLoadAssumptionsEnv " r:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let (assumptions, rv) := (Lean.mkIdent (ns ++ `Assumptions), Lean.mkIdent (ns ++ `rowView))
  let rav := Lean.mkIdent (ns ++ `ramAccessView)
  let opB := Lean.mkIdent (ns ++ `Inputs ++ `op_b_val)
  let opC := Lean.mkIdent (ns ++ `Inputs ++ `op_c_imm)
  let (base, immediate, ram) :=
    (Lean.mkIdent `base, Lean.mkIdent `immediate, Lean.mkIdent `ram)
  `(tactic|
    (rw [$(Lean.mkIdent `circuitRowViewOf_eq_typed):ident] at $base:ident $immediate:ident
     rw [$(Lean.mkIdent `circuitRamAccessOf_eq_typed):ident] at $ram:ident
     unfold $assumptions:ident
     refine ⟨?_, ?_, ?_⟩
     · simpa only [$opB:ident, $rv:ident, Circuits.Types.ITypeReader.toAdapterView] using $base
     · simpa only [$opC:ident, $rv:ident, Circuits.Types.ITypeReader.toAdapterView] using $immediate
     · simpa only [$rav:ident] using $ram))

/-- Peel a chip's exposed Memory interaction list down to `layout`'s message constructors. The
per-chip closing `simp only` over the message projections stays at the call site: its lemma list
is what differs between the register-writing loads, `LoadX0`, and the stores. -/
scoped macro "chipMemoryValues " field:ident r:ident layout:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let inputs := Lean.mkIdent (ns ++ `Inputs)
  let (main, iwm) :=
    (Lean.mkIdent (ns ++ `main), Lean.mkIdent (ns ++ `interactionsWith_memory_eq))
  let emi := Lean.mkIdent (ns ++ `exposedMemoryInteractions)
  let env := Lean.mkIdent `env
  `(tactic|
    (rw [Operations.interactionValuesWith_eq_map, Component.interactionsWith_eq]
     change List.map (AbstractInteraction.eval $env)
         ((($main (varFromOffset $inputs 0)).operations
           (size $inputs)).interactionsWith (memoryChannel (p := $field)).toRaw) = _
     rw [$iwm:ident]
     simp only [$emi:ident, $layout:ident, List.map_cons, List.map_nil,
       TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw,
       Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]))

/-- Lift a chip's evaluated Memory list to the folded decoded-row boundary against `layout`. -/
scoped macro "chipTypedMemoryInteractions " field:ident r:ident layout:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let component := Lean.mkIdent (ns ++ `component)
  let (circ, inputs) := (Lean.mkIdent (ns ++ `circuit), Lean.mkIdent (ns ++ `Inputs))
  let desc := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor"))
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vw := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_view"))
  let ra := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_ramAccess"))
  let values := Lean.mkIdent (.mkSimple (s ++ "Chip_memoryInteractionValues_eq"))
  let (decoded, data, hchip) := (Lean.mkIdent `decoded, Lean.mkIdent `data, Lean.mkIdent `hchip)
  `(tactic|
    (apply $(Lean.mkIdent `typedMemoryInteractions_of_values):ident $desc $layout ?_
       $decoded $data $hchip
     intro env
     have inputEq : Eval.eval env (varFromOffset $inputs 0) =
         ($component (p := $field)).rowInput env :=
       eval_varFromOffset_valueFromOffset $inputs 0 env
     have outputEq : Eval.eval env
         (($circ (p := $field)).output (varFromOffset $inputs 0) (size $inputs)) =
         ($component (p := $field)).rowOutput env := rfl
     simp only [$tbl:ident, $vw:ident, $ra:ident, Option.getD_some]
     rw [← inputEq, ← outputEq]
     exact $values:ident env))

/-- An inert default used only to totalize the descriptor-independent shape projection. Concrete
memory descriptors immediately rewrite their registered projection to `some`; no theorem treats
this value as an authenticated RAM access. -/
@[expose] def zeroRamAccess : Trace.RamAccessView (ZMod p) :=
  ⟨0, 0, 0, 0, 0, #v[0, 0, 0], #v[0, 0, 0, 0], #v[0, 0, 0, 0]⟩

@[expose] noncomputable def decodedRamAccess (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) : Trace.RamAccessView (ZMod p) :=
  (decoded.toChipRow data).ramAccess.getD zeroRamAccess

/-- Opaque typed input of a completed circuit. This is the safe projection boundary for facts that
depend only on the committed input: its explicit result type prevents `whnf` from normalizing the
completed output merely to discover a field of the input. -/
@[expose, irreducible] noncomputable def circuitRowInputOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) : Input (ZMod p) :=
  ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env

/-- Opaque typed output paired with `circuitRowInputOf`. -/
@[expose, irreducible] noncomputable def circuitRowOutputOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) : Output (ZMod p) :=
  ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowInputOf_eq_component {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) :
    circuitRowInputOf circuit generation env =
      ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env := by
  unfold circuitRowInputOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowOutputOf_eq_component {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) :
    circuitRowOutputOf circuit generation env =
      ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env := by
  unfold circuitRowOutputOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowInputOf_eq_eval {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) :
    circuitRowInputOf circuit generation env =
      Eval.eval env (varFromOffset (F := ZMod p) Input 0) := by
  rw [circuitRowInputOf_eq_component]
  exact (eval_varFromOffset_valueFromOffset Input 0 env).symm

/-- Transport a semantic row fact from a literal supported-chip descriptor to the opaque typed
input/output projections. Keeping `kind` and `circuit` as variables prevents dependent unification
from reducing a completed concrete circuit. -/
theorem chipSpec_of_literalDescriptor
    (kind : ChipKind p)
    (circuit : @GeneralFormalCircuit (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols)
    (generation : @WitnessGeneration.Generation (ZMod p) inferInstance kind.Inputs kind.provableInputs)
    (specEq : @GeneralFormalCircuit.Spec (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols circuit = kind.chipSpec)
    (id : InstructionChipId)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
      data physical).chipSpec data) :
    kind.chipSpec
      (@circuitRowInputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      (@circuitRowOutputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      data := by
  let : ProvableType kind.Inputs := kind.provableInputs
  let : ProvableType kind.Cols := kind.provableCols
  rw [circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]
  exact h

/-- `advanceReady` companion to `chipSpec_of_literalDescriptor`. -/
theorem advanceReady_of_literalDescriptor
    (kind : ChipKind p)
    (circuit : @GeneralFormalCircuit (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols)
    (generation : @WitnessGeneration.Generation (ZMod p) inferInstance kind.Inputs kind.provableInputs)
    (specEq : @GeneralFormalCircuit.Spec (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols circuit = kind.chipSpec)
    (id : InstructionChipId)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : kind.advanceReady
      (@circuitRowInputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      (@circuitRowOutputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      program state) :
    ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
      data physical).kind.advanceReady
      ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
        data physical).inputs
      ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
        data physical).cols
      program state := by
  let : ProvableType kind.Inputs := kind.provableInputs
  let : ProvableType kind.Cols := kind.provableCols
  rw [circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component] at h
  exact h

/-- Opaque evaluation spelling shared by concrete memory chips. Keeping a completed chip's output
folded is essential at the dependent decoder boundary: unification must not normalize the whole
`GeneralFormalCircuit` merely to compare two row-view expressions. -/
@[expose, irreducible] noncomputable def circuitRowViewOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
    (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env)

/-- Opaque evaluated RAM projection paired with `circuitRowViewOf`. -/
@[expose, irreducible] noncomputable def circuitRamAccessOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (env : Environment (ZMod p)) : Trace.RamAccessView (ZMod p) :=
  access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
    (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env)

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowViewOf_eq {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRowViewOf circuit generation view env =
      view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env) := by
  unfold circuitRowViewOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRamAccessOf_eq {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRamAccessOf circuit generation access env =
      access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env) := by
  unfold circuitRamAccessOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- Rewrite a folded row view to the opaque typed input/output projections without exposing the
completed circuit. -/
theorem circuitRowViewOf_eq_typed {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRowViewOf circuit generation view env =
      view (circuitRowInputOf circuit generation env) (circuitRowOutputOf circuit generation env) := by
  rw [circuitRowViewOf_eq, circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- RAM-access companion to `circuitRowViewOf_eq_typed`. -/
theorem circuitRamAccessOf_eq_typed {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRamAccessOf circuit generation access env =
      access (circuitRowInputOf circuit generation env) (circuitRowOutputOf circuit generation env) := by
  rw [circuitRamAccessOf_eq, circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]

/-- Lift a descriptor-level equality for evaluated Memory interactions to the exact typed
decoded-row boundary. The proof rewrites only the folded `view`/`ramAccess` decoder interfaces, so
concrete memory chips never unfold the large dependent `decodeRow` term. -/
theorem typedMemoryInteractions_of_values (chip : SupportedChip p)
    (layout : Trace.RowView (ZMod p) → Trace.RamAccessView (ZMod p) →
      List (TypedInteraction (memoryChannel (p := p))))
    (values : ∀ env : Environment (ZMod p),
      chip.table.operations.interactionValuesWith memoryChannel.toRaw env =
        (layout
          (chip.kind.view (chip.table.rowInput env) (chip.table.rowOutput env))
          ((chip.kind.ramAccess
            (chip.table.rowInput env) (chip.table.rowOutput env)).getD
              zeroRamAccess)).map TypedInteraction.raw)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip) :
    decoded.interactionsWith data memoryChannel =
      layout (decoded.toChipRow data).view (decodedRamAccess decoded data) := by
  rw [DecodedInstructionRow.toChipRow_view]
  unfold decodedRamAccess
  rw [DecodedInstructionRow.toChipRow_ramAccess]
  obtain ⟨actualChip, physical⟩ := decoded
  have hchip' : actualChip = chip := hchip
  subst hchip'
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment] using
    values (Environment.fromArray physical data)

end MemoryShape
end SP1Clean.Soundness
