module

public import SP1Clean.Soundness.Grounding.RowWiring
import SP1Clean.Alignment.Chips.AddChip.Contracts

/-! # R-type grounding and the ADD and SUB instances

The register adapter orders the canonical R-type messages into a timed
carrier. The ADD and SUB proofs obtain the required message shape and
access timestamps from the corresponding chip contracts.
-/

public section

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Semantics
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

section RType

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The Memory key of a read-prior pull is the canonical register location of its index. -/
private theorem locOf_rtypePriorMessage (view : Trace.RowView (ZMod p)) (x : ZMod p)
    (access : Circuits.Types.RegisterAccessCols (ZMod p)) (bound : x.val < 32) :
    MemoryMsg.locOf (rtypePriorMessage view x access) = MemLoc.reg (BitVec.ofNat 5 x.val) :=
  MemoryMsg.locOf_register _ _ (registerIndexCast x bound) rfl rfl

omit [Fact (2 ^ 25 < p)] in
/-- The Memory key of a read-back push, at any effect offset. -/
private theorem locOf_rtypeReadBackMessage (view : Trace.RowView (ZMod p)) (x : ZMod p)
    (access : Circuits.Types.RegisterAccessCols (ZMod p)) (delta : ZMod p) (bound : x.val < 32) :
    MemoryMsg.locOf (rtypeReadBackMessage view x access delta) =
      MemLoc.reg (BitVec.ofNat 5 x.val) :=
  MemoryMsg.locOf_register _ _ (registerIndexCast x bound) rfl rfl

omit [Fact (2 ^ 25 < p)] in
/-- The Memory key of the committed `op_a` write push. -/
private theorem locOf_rtypeWriteMessage (view : Trace.RowView (ZMod p))
    (bound : view.adapter.op_a.val < 32) :
    MemoryMsg.locOf (rtypeWriteMessage view) =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_a.val) :=
  MemoryMsg.locOf_register _ _ (registerIndexCast _ bound) rfl rfl

/-- Split a membership hypothesis against one of the exact three-element `memPulls`/`memPushes`
lists below.  The `rfl` patterns are built with `mkIdent`: a quotation-local `rfl` is renamed by
hygiene and would then bind a *name* instead of substituting. -/
local macro "threeElementCases " h:ident ", " listEq:term : tactic => do
  let rfl' := Lean.mkIdent `rfl
  `(tactic| (
    rw [$listEq:term] at $h:ident
    simp only [List.mem_cons, List.not_mem_nil, or_false] at $h:ident
    rcases $h:ident with $rfl':ident | $rfl':ident | $rfl':ident))

/-! ### The R-type wiring bundle -/

/-- **The R-type reader-shape wiring**: for any row whose semantic bus
record has the canonical R-type shape — three read-prior pulls at the window start, two read-backs
at `+ 3`/`+ 2`, and the `op_a` write at `+ 4` — the whole `RowWiring` bundle follows from the
CPUState clock byte bounds, the reader's `op_a < 32` decode bound, and the write value's range
check.  No `op_b`/`op_c` register-index bound is needed: a read-back push re-asserts its own pull's
location and value, and the adapter's step fact handles both location kinds. -/
private theorem rowWiring_rtype {view : Trace.RowView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.regWrite)
    (opa_lt : view.adapter.op_a.val < 32)
    (write_isU64 : Word.isU64 view.rdWrite)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [rtypeReadBackMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory 3,
       rtypeReadBackMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory 2,
       rtypeWriteMessage view]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    threeElementCases hmp, pulls_eq <;> rfl
  opA_pull := by
    intro index hidx
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index hidx rfl rfl
  opB_pull := by
    intro index himm hidx
    refine ⟨(rtypePriorMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index hidx rfl rfl
  opC_pull := by
    intro index himm hidx
    refine ⟨(rtypePriorMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index hidx rfl rfl
  write_push := by
    intro _ index hidx
    refine ⟨rtypeWriteMessage view, ?_, ?_, rfl⟩
    · rw [pushes_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index hidx rfl rfl
  push_classified := by
    intro m hm
    threeElementCases hm, pushes_eq
    · refine ClassifiedPush.readBack bounds statePull_eq val_3_zmod_p (by decide) ?_ ?_
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro _ _
        rw [commit_eq]
        rfl
    · refine ClassifiedPush.readBack bounds statePull_eq val_2_zmod_p (by decide) ?_ ?_
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro _ _
        rw [commit_eq]
        rfl
    · exact ClassifiedPush.write bounds statePull_eq (by rw [commit_eq]; rfl) opa_lt write_isU64
  push_clkBound := by
    intro m hm
    -- each push sits at `clk_0_16 + clk_16_24 * 65536 + δ` with `δ ∈ {3, 2, 4}`
    threeElementCases hm, pushes_eq
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p (by omega)
        bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 2 val_2_zmod_p (by omega)
        bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p (by omega)
        bounds.clk0 bounds.clk1
  ram_frame := by
    intro program s s' heff _ cell v _ hcontent
    rw [locContent_ram_congr (heff.mem.1 (by rw [commit_eq]; rfl)) cell]
    exact hcontent

/-! ### The immutable R-type wiring bundle -/

/-- The no-write R-type sibling of `rowWiring_rtype`. All three register slots are sources and are
read back unchanged at `+4`, `+3`, and `+2`; in particular, the `op_a` message at the architectural
write slot is a genuine read-back rather than a destination write. -/
theorem rowWiring_immutableRtype {view : Trace.RowView (ZMod p)}
    {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.noWrite)
    (opa_lt : view.adapter.op_a.val < 32)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3,
       rtypeReadBackMessage view view.adapter.op_c[0] view.adapter.op_c_memory 2]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    threeElementCases hmp, pulls_eq <;> rfl
  opA_pull := by
    intro index indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opB_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opC_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  write_push := by
    intro writes
    rw [commit_eq] at writes
    exact Bool.noConfusion writes
  push_classified := by
    intro message messageMem
    threeElementCases messageMem, pushes_eq
    · refine ClassifiedPush.preserveA bounds statePull_eq (by rw [commit_eq]; rfl) opa_lt ?_
      rw [pulls_eq]
      exact List.mem_cons_self
    · refine ClassifiedPush.readBack bounds statePull_eq val_3_zmod_p (by decide) ?_ ?_
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro _ _
        rw [commit_eq]
        rfl
    · refine ClassifiedPush.readBack bounds statePull_eq val_2_zmod_p (by decide) ?_ ?_
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro _ _
        rw [commit_eq]
        rfl
  push_clkBound := by
    intro message messageMem
    threeElementCases messageMem, pushes_eq
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 2 val_2_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  ram_frame := by
    intro program s s' heff _ cell v _ hcontent
    rw [locContent_ram_congr (heff.mem.1 (by rw [commit_eq]; rfl)) cell]
    exact hcontent

/-! ### The aligned R-type touch carrier -/

/-- **The aligned R-type touch list** (the `AlignedCarrier` sibling of `rowWiring_rtype`'s wiring):
the three produced pushes — op_c's read-back at `+ 2`, op_b's at `+ 3`, and the op_a write at `+ 4`
— each paired *positionally* with the same-location prior read at that push's own micro-time.  The
touches are listed in strictly ascending push-time order (`+ 2 < + 3 < + 4`), so every per-key filter
sublist is push-time sorted even when op_b/op_c alias the same register (`add x3, x1, x1`) — no
register-index distinctness is needed.  Feeding this to `alignedOf` re-pairs the ordinary carrier's
window-start pulls with the produced pushes, exactly the positional `RowOK` shape the timed grounding
walk consumes. -/
@[expose] def rtypeTouches (view : Trace.RowView (ZMod p)) (rf : Semantics.RowFacts p) : List (Touch p) :=
  [((rtypePriorMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory,
       StateMsg.timeNat rf.statePull + 2),
     rtypeReadBackMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory 2),
   ((rtypePriorMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory,
       StateMsg.timeNat rf.statePull + 3),
     rtypeReadBackMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory 3),
   ((rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
       StateMsg.timeNat rf.statePull),
     rtypeWriteMessage view)]

/-- Immutable R-type touches, in ascending push-time order. -/
@[expose] def immutableRtypeTouches (view : Trace.RowView (ZMod p))
    (rf : Semantics.RowFacts p) : List (Touch p) :=
  [((rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory,
       StateMsg.timeNat rf.statePull + 2),
     rtypeReadBackMessage view view.adapter.op_c[0] view.adapter.op_c_memory 2),
   ((rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
       StateMsg.timeNat rf.statePull + 3),
     rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3),
   ((rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
       StateMsg.timeNat rf.statePull),
     rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4)]

/-- **The R-type reader-shape aligned carrier** (SP-2's `rowAligned_rtype`, the `AlignedCarrier`
sibling of `rowWiring_rtype`): from the same in-circuit numeric facts plus the reader's per-operand
timestamp `Spec`s and clock bounds, produce the two non-assembly inputs `rowOK_alignedOf` consumes —
`AlignsWith (alignedOf rf (rtypeTouches …)) rf`, the per-slot `TouchOK`, and the per-key push-time
`IsChain` — so a caller need only supply the `+ 8` step and mod-8 alignment (both `initialClock`-level)
to obtain the walk's `RowOK`.

Unlike `rowWiring_rtype` this needs the two source operands' index bounds (`opb_lt`/`opc_lt`) and the
per-operand register-access `RegisterAccessTimestamp.Spec`s at the pushes' access clocks and their
prior records' 24-bit `ClkBound`s (all supplied by `RTypeReader.Spec` — the `+ 4`/`+ 3`/`+ 2` slots and
the Phase-G tail).  It does **not** need register-index distinctness: because `rtypeTouches` lists the
pushes in ascending push-time order, the per-key `IsChain` holds even for the SP-6 register-alias rows
(`add x3, x1, x1`, whose op_b/op_c read-backs share a key). -/
theorem rowAligned_rtype {view : Trace.RowView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (_real : view.is_real = 1)
    (opa_lt : view.adapter.op_a.val < 32)
    (opb_lt : (view.adapter.op_b[0]).val < 32)
    (opc_lt : (view.adapter.op_c[0]).val < 32)
    (statePull_eq : rf.statePull = statePullOfView view)
    (pulls_eq : rf.memPulls =
      [(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [rtypeReadBackMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory 3,
       rtypeReadBackMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory 2,
       rtypeWriteMessage view])
    (hslots : ∀ tc ∈ rtypeTouches view rf, SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
      (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
        MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) :
    AlignsWith (alignedOf rf (rtypeTouches view rf)) rf ∧
      (∀ tc ∈ rtypeTouches view rf,
        TouchOK (StateMsg.timeNat rf.statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((rtypeTouches view rf).filter (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ rtypeTouches view rf, SP1Clean.Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ rtypeTouches view rf, SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  -- Register-index → location facts (used everywhere).
  have hlocPriorA := locOf_rtypePriorMessage view _ view.adapter.op_a_memory opa_lt
  have hlocPriorB := locOf_rtypePriorMessage view _ view.adapter.op_b_memory opb_lt
  have hlocPriorC := locOf_rtypePriorMessage view _ view.adapter.op_c_memory opc_lt
  have hlocReadB := locOf_rtypeReadBackMessage view _ view.adapter.op_b_memory 3 opb_lt
  have hlocReadC := locOf_rtypeReadBackMessage view _ view.adapter.op_c_memory 2 opc_lt
  have hlocWrite := locOf_rtypeWriteMessage view opa_lt
  -- Read-back / write time equalities.
  have tb : MemoryMsg.timeNat
      (rtypeReadBackMessage view (view.adapter.op_b[0]) view.adapter.op_b_memory 3)
      = StateMsg.timeNat rf.statePull + 3 := by
    rw [statePull_eq]
    exact timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega)
  have tc2 : MemoryMsg.timeNat
      (rtypeReadBackMessage view (view.adapter.op_c[0]) view.adapter.op_c_memory 2)
      = StateMsg.timeNat rf.statePull + 2 := by
    rw [statePull_eq]
    exact timeNat_rtypeReadBackMessage bounds _ _ val_2_zmod_p (by omega)
  have tw : MemoryMsg.timeNat (rtypeWriteMessage view) = StateMsg.timeNat rf.statePull + 4 := by
    rw [statePull_eq]
    exact timeNat_rtypeWriteMessage bounds
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- AlignsWith via the generic constructor
    refine alignsWith_alignedOf rf (rtypeTouches view rf) ?_ ?_ ?_ ?_ ?_
    · -- hpush: the aligned pushes permute the ordinary produced list (op_c/op_b read-backs swap)
      rw [pushes_eq]
      simp only [rtypeTouches, List.map_cons, List.map_nil]
      exact List.Perm.swap _ _ _
    · -- hpull: the aligned pull messages permute the ordinary ones (reversal of the three priors)
      rw [pulls_eq]
      simp only [rtypeTouches, List.map_cons, List.map_nil]
      refine (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
        (List.Perm.swap _ _ _))
    · intro mp hmp
      threeElementCases hmp, pulls_eq
      · exact ⟨_, hlocPriorA⟩
      · exact ⟨_, hlocPriorB⟩
      · exact ⟨_, hlocPriorC⟩
    · intro mp hmp
      threeElementCases hmp, pulls_eq <;> rfl
    · intro mp hmp
      threeElementCases hmp, pulls_eq
      · -- op_a prior ↦ the write touch (still 3rd)
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          rfl, by dsimp only; omega, by dsimp only; omega⟩
      · -- op_b prior ↦ op_b read-back (now 2nd)
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
      · -- op_c prior ↦ op_c read-back (now 1st)
        exact ⟨_, List.mem_cons_self, rfl, by dsimp only; omega, by dsimp only; omega⟩
  · -- the per-slot `TouchOK`
    intro tc htc
    simp only [rtypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · -- op_c read-back at + 2
      refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, tc2⟩⟩
      · dsimp only; rw [hlocReadC, hlocPriorC]
      · dsimp only; omega
      · dsimp only; simp only [hlocPriorC, readWindow_reg]; omega
    · -- op_b read-back at + 3
      refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, tb⟩⟩
      · dsimp only; rw [hlocReadB, hlocPriorB]
      · dsimp only; omega
      · dsimp only; simp only [hlocPriorB, readWindow_reg]; omega
    · -- op_a write at + 4
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · dsimp only; rw [hlocWrite, hlocPriorA]
      · dsimp only; omega
      · dsimp only; simp only [hlocPriorA, readWindow_reg]; omega
      · dsimp only; rw [hlocWrite, writeOffset_reg]; exact tw
  · -- per-key push-time `IsChain` (distinctness-free: the full touch list is strictly push-time
    -- sorted, so every per-key filter sublist is sorted, hence a chain — this admits alias rows)
    have hpair : List.Pairwise
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        (rtypeTouches view rf) := by
      simp only [rtypeTouches]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only; rw [tc2, tb]; omega
        · dsimp only; rw [tc2, tw]; omega
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl
        dsimp only; rw [tb, tw]; omega
      · intro x hx
        simp only [List.not_mem_nil] at hx
    intro loc
    exact (List.Pairwise.sublist List.filter_sublist hpair).isChain
  · -- the per-push `ClkBound` (`hpushClk` for `rowOK_alignedOf`): each push sits at
    -- `clk_0_16 + clk_16_24 * 65536 + δ` with `δ ∈ {2, 3, 4}` (the rtypeTouches order:
    -- op_c read-back @ +2, op_b read-back @ +3, op_a write @ +4), constraint-only from `bounds`.
    intro tc htc
    simp only [rtypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 2 val_2_zmod_p (by omega)
        bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p (by omega)
        bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p (by omega)
        bounds.clk0 bounds.clk1
  · -- the currency-free **conditional** `slot` (`prev_clk < access_clk` given the pulled record's
    -- received `ClkBound`) is supplied by the six-pack caller from the retained reader's finished
    -- Byte guarantees; no nested chip `Spec` is unfolded here.
    exact hslots

/-- Aligned carrier for an immutable three-register row. It differs from `rowAligned_rtype` only
at the final `+4` effect: source A is read back unchanged instead of receiving a computed value. -/
theorem rowAligned_immutableRtype {view : Trace.RowView (ZMod p)}
    {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (_real : view.is_real = 1)
    (opa_lt : view.adapter.op_a.val < 32)
    (opb_lt : view.adapter.op_b[0].val < 32)
    (opc_lt : view.adapter.op_c[0].val < 32)
    (statePull_eq : rf.statePull = statePullOfView view)
    (pulls_eq : rf.memPulls =
      [(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3,
       rtypeReadBackMessage view view.adapter.op_c[0] view.adapter.op_c_memory 2])
    (hslots : ∀ tc ∈ immutableRtypeTouches view rf,
      SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) :
    AlignsWith (alignedOf rf (immutableRtypeTouches view rf)) rf ∧
      (∀ tc ∈ immutableRtypeTouches view rf,
        TouchOK (StateMsg.timeNat rf.statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((immutableRtypeTouches view rf).filter
          (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ immutableRtypeTouches view rf,
        SP1Clean.Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ immutableRtypeTouches view rf,
        SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  have hlocPriorA := locOf_rtypePriorMessage view _ view.adapter.op_a_memory opa_lt
  have hlocPriorB := locOf_rtypePriorMessage view _ view.adapter.op_b_memory opb_lt
  have hlocPriorC := locOf_rtypePriorMessage view _ view.adapter.op_c_memory opc_lt
  have hlocReadA := locOf_rtypeReadBackMessage view _ view.adapter.op_a_memory 4 opa_lt
  have hlocReadB := locOf_rtypeReadBackMessage view _ view.adapter.op_b_memory 3 opb_lt
  have hlocReadC := locOf_rtypeReadBackMessage view _ view.adapter.op_c_memory 2 opc_lt
  have tc2 : MemoryMsg.timeNat
      (rtypeReadBackMessage view view.adapter.op_c[0] view.adapter.op_c_memory 2) =
      StateMsg.timeNat rf.statePull + 2 := by
    rw [statePull_eq]
    exact timeNat_rtypeReadBackMessage bounds _ _ val_2_zmod_p (by omega)
  have tb : MemoryMsg.timeNat
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3) =
      StateMsg.timeNat rf.statePull + 3 := by
    rw [statePull_eq]
    exact timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega)
  have ta : MemoryMsg.timeNat
      (rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4) =
      StateMsg.timeNat rf.statePull + 4 := by
    rw [statePull_eq]
    exact timeNat_rtypeReadBackMessage bounds _ _ val_4_zmod_p (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine alignsWith_alignedOf rf (immutableRtypeTouches view rf) ?_ ?_ ?_ ?_ ?_
    · rw [pushes_eq]
      simp only [immutableRtypeTouches, List.map_cons, List.map_nil]
      refine (List.Perm.swap _ _ _).trans
        ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
    · rw [pulls_eq]
      simp only [immutableRtypeTouches, List.map_cons, List.map_nil]
      refine (List.Perm.swap _ _ _).trans
        ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
    · intro mp hmp
      threeElementCases hmp, pulls_eq
      · exact ⟨_, hlocPriorA⟩
      · exact ⟨_, hlocPriorB⟩
      · exact ⟨_, hlocPriorC⟩
    · intro mp hmp
      threeElementCases hmp, pulls_eq <;> rfl
    · intro mp hmp
      threeElementCases hmp, pulls_eq
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          rfl, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨_, List.mem_cons_self, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
  · intro tc htc
    simp only [immutableRtypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, tc2⟩⟩
      · dsimp only; rw [hlocReadC, hlocPriorC]
      · dsimp only; omega
      · dsimp only; simp only [hlocPriorC, readWindow_reg]; omega
    · refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, tb⟩⟩
      · dsimp only; rw [hlocReadB, hlocPriorB]
      · dsimp only; omega
      · dsimp only; simp only [hlocPriorB, readWindow_reg]; omega
    · refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · dsimp only; rw [hlocReadA, hlocPriorA]
      · dsimp only; omega
      · dsimp only; simp only [hlocPriorA, readWindow_reg]; omega
      · dsimp only; rw [hlocReadA, writeOffset_reg]; exact ta
  · have hpair : List.Pairwise
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        (immutableRtypeTouches view rf) := by
      simp only [immutableRtypeTouches]
      refine List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only; rw [tc2, tb]; omega
        · dsimp only; rw [tc2, ta]; omega
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl
        dsimp only; rw [tb, ta]; omega
      · intro x hx
        simp only [List.not_mem_nil] at hx
    intro loc
    exact (List.Pairwise.sublist List.filter_sublist hpair).isChain
  · intro tc htc
    simp only [immutableRtypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 2 val_2_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  · exact hslots

end RType

/-! ## Canonical R-type interaction contract

The register-register chips all expose the same six Memory interactions.  Naming that evaluated
shape once lets wiring, aligned-carrier construction, and operand binding share one structural
anchor instead of maintaining three parallel per-chip projections. -/

open SP1Clean.Channels (memoryChannel byteChannel)

section RTypeInteractionShape

variable [Fact (2 ^ 25 < p)]

/-- The canonical typed six-pack emitted by an active-or-padding R-type row. -/
@[expose] noncomputable def rtypeMemoryInteractions (view : Trace.RowView (ZMod p)) :
    List (TypedInteraction (memoryChannel (p := p))) :=
  [TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_c[0] view.adapter.op_c_memory 2),
   TypedInteraction.pushedIfValue memoryChannel view.is_real (rtypeWriteMessage view)]

/-- Descriptor-level structural contract for the canonical R-type Memory six-pack. -/
@[expose] def RTypeMemoryInteractionShape (chip : SupportedChip p) : Prop :=
  ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      decoded.interactionsWith data memoryChannel =
        rtypeMemoryInteractions (decoded.toChipRow data).view

/-- The two source words of an active canonical R-type row inherit `isU64` from the exact prior
record pulls and the finished Memory channel.  This is structural bus currency, independent of the
chip's arithmetic `Spec`; chips such as DivRem use it to discharge their soundness assumptions. -/
theorem rtypeOperandWords_isU64_of_shape {chip : SupportedChip p}
    (shape : RTypeMemoryInteractionShape chip) (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (guarantees : decoded.chip.table.operations.ChannelGuarantees memoryChannel.toRaw
      (decoded.environment data)) :
    Word.isU64 (decoded.toChipRow data).view.adapter.op_b_memory.prev_value ∧
      Word.isU64 (decoded.toChipRow data).view.adapter.op_c_memory.prev_value := by
  let view := (decoded.toChipRow data).view
  let pullB := TypedInteraction.pulledIfValue memoryChannel view.is_real
    (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory)
  let pullC := TypedInteraction.pulledIfValue memoryChannel view.is_real
    (rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory)
  have pullBMem : pullB ∈ decoded.interactionsWith data memoryChannel := by
    rw [shape decoded data hchip]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have pullCMem : pullC ∈ decoded.interactionsWith data memoryChannel := by
    rw [shape decoded data hchip]
    exact List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pullBActive : pullB.mult = 1 := by
    simp only [pullB, TypedInteraction.pulledIfValue_mult, view, real]
  have pullCActive : pullC.mult = 1 := by
    simp only [pullC, TypedInteraction.pulledIfValue_mult, view, real]
  have bGuarantee := TypedInteraction.guarantee_of_channelGuarantees
    decoded.chip.table.operations memoryChannel (decoded.environment data) pullB pullBMem
    guarantees ⟨rfl, pullBActive⟩
  have cGuarantee := TypedInteraction.guarantee_of_channelGuarantees
    decoded.chip.table.operations memoryChannel (decoded.environment data) pullC pullCMem
    guarantees ⟨rfl, pullCActive⟩
  constructor
  · simpa only [Channels.memoryChannel, pullB, TypedInteraction.pulledIfValue_message,
      MemoryMsg.isU64, rtypePriorMessage] using bGuarantee.1
  · simpa only [Channels.memoryChannel, pullC, TypedInteraction.pulledIfValue_message,
      MemoryMsg.isU64, rtypePriorMessage] using cGuarantee.1

/-- The three active register timestamp facts carried by an R-type semantic row. -/
@[expose] def RTypeTimestampBounds (view : Trace.RowView (ZMod p)) : Prop :=
  ActiveTimestampBounds view.adapter.op_a_memory.access_timestamp.prev_low
      view.adapter.op_a_memory.access_timestamp.diff_low_limb
      (view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 4) ∧
    ActiveTimestampBounds view.adapter.op_b_memory.access_timestamp.prev_low
        view.adapter.op_b_memory.access_timestamp.diff_low_limb
        (view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 3) ∧
      ActiveTimestampBounds view.adapter.op_c_memory.access_timestamp.prev_low
        view.adapter.op_c_memory.access_timestamp.diff_low_limb
        (view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 2)

/-- Scalar binding between one retained `RTypeReader` and the public semantic row view.  Keeping
the contract scalar prevents a consumer from normalizing either evaluated nested structure. -/
structure RTypeTimestampBinding
    (readerReal aPrev aDiff bPrev bDiff cPrev cDiff targetA targetB targetC : ZMod p)
    (view : Trace.RowView (ZMod p)) : Prop where
  real_eq : readerReal = view.is_real
  aPrev_eq : aPrev = view.adapter.op_a_memory.access_timestamp.prev_low
  aDiff_eq : aDiff = view.adapter.op_a_memory.access_timestamp.diff_low_limb
  bPrev_eq : bPrev = view.adapter.op_b_memory.access_timestamp.prev_low
  bDiff_eq : bDiff = view.adapter.op_b_memory.access_timestamp.diff_low_limb
  cPrev_eq : cPrev = view.adapter.op_c_memory.access_timestamp.prev_low
  cDiff_eq : cDiff = view.adapter.op_c_memory.access_timestamp.diff_low_limb
  targetA_eq : targetA = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 4
  targetB_eq : targetB = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 3
  targetC_eq : targetC = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 2

/-- Chip-local contract locating the retained `RTypeReader` and binding precisely the timestamp
scalars used by the aligned carrier.  This is a named `Prop` inductive rather than a reducible
existential: completed chips may have hundreds of output columns, and unfolding the contract merely
to recognize its result sort would otherwise force `whnf` through the concrete circuit record. -/
inductive CircuitRTypeTimestampContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p)) : Prop where
  | intro (readerOffset : ℕ) (readerInput : Var Readers.RTypeReader.Inputs (ZMod p))
      (reader_mem :
        ⟨readerOffset,
          (Readers.RTypeReader.circuit (p := p)).toSubcircuit readerOffset readerInput⟩ ∈
          ((circuit.main (varFromOffset (F := ZMod p) Input 0)).operations
            (size Input)).subcircuits)
      (binding : ∀ env : Environment (ZMod p),
        RTypeTimestampBinding
          (Expression.eval env readerInput.is_real)
          (Expression.eval env readerInput.cols.op_a_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_a_memory.access_timestamp.diff_low_limb)
          (Expression.eval env readerInput.cols.op_b_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_b_memory.access_timestamp.diff_low_limb)
          (Expression.eval env readerInput.cols.op_c_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_c_memory.access_timestamp.diff_low_limb)
          (Expression.eval env (readerInput.clk_low + 4))
          (Expression.eval env (readerInput.clk_low + 3))
          (Expression.eval env (readerInput.clk_low + 2))
          (view (Eval.eval env (varFromOffset (F := ZMod p) Input 0))
            (Eval.eval env
              (circuit.output (varFromOffset (F := ZMod p) Input 0) (size Input))))) :
      CircuitRTypeTimestampContract circuit view

/-- Finished Byte guarantees specialize any retained R-type timestamp contract to the semantic row. -/
theorem rtypeTimestampBounds_of_contract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (contract : CircuitRTypeTimestampContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    RTypeTimestampBounds (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))) := by
  obtain ⟨readerOffset, readerInput, readerMem, binding⟩ := contract
  let component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation }
  let env := Environment.fromArray physical data
  have rowGuarantees : component.rowOperations.ChannelGuarantees byteChannel.toRaw env :=
    (Component.channelGuarantees_iff env byteChannel.toRaw).mp guarantees
  have readerGuarantees := channelGuarantees_subcircuit_of_mem byteChannel.toRaw env
    component.rowOperations
    ((Readers.RTypeReader.circuit (p := p)).toSubcircuit readerOffset readerInput)
    readerMem rowGuarantees
  have inputEq : Eval.eval env (varFromOffset Input 0) = component.rowInput env :=
    eval_varFromOffset_valueFromOffset Input 0 env
  have outputEq : Eval.eval env
      (circuit.output (varFromOffset Input 0) (size Input)) = component.rowOutput env := by
    simp only [component, Component.rowOutput, circuit_norm]
  have bound := binding env
  rw [inputEq, outputEq] at bound
  have readerReal : Expression.eval env readerInput.is_real = 1 := bound.real_eq.trans real
  have timestampBounds := Readers.RTypeReader.timestampSpecs_of_byteGuarantees readerInput
    readerOffset env readerGuarantees readerReal
  unfold RTypeTimestampBounds
  rwa [bound.aPrev_eq, bound.aDiff_eq, bound.bPrev_eq, bound.bDiff_eq, bound.cPrev_eq,
    bound.cDiff_eq, bound.targetA_eq, bound.targetB_eq, bound.targetC_eq] at timestampBounds

end RTypeInteractionShape

/-! ## The Add anchor

Add validates the whole pipeline: its exact Memory emissions are evaluated once from the circuit's
public exposed list (`AddChip.exposedMemoryInteractions`), and the numeric wiring inputs are extracted
from the finished Byte channel, the chip `Spec`, and the row's own push `Requirements`. (The former
Add-specific `addRow_engineFacts` end-to-end instance was retired with the D0 conditional-feed
refactor — see the note further below; `ChipGroundingContracts.engineFacts` supersedes it.) -/

section AddAnchor

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The Add instruction descriptor (entry 0 of `supportedChips`). -/
@[expose] def addChipDescriptor : SupportedChip p :=
  ⟨.add, AddChip.kind, AddChip.circuit, AddChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
/-- The Add row view denoted by one physical environment. -/
@[expose] noncomputable def addViewOf (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  AddChip.rowView ((AddChip.component (p := p)).rowInput env)
    ((AddChip.component (p := p)).rowOutput env)

omit [Fact (2 ^ 25 < p)] in
/-- The Add row view's selector is the component input selector.  This tiny evaluator boundary keeps
clients from asking unification to normalize the complete concrete Add circuit just to project it. -/
theorem addViewOf_isReal (env : Environment (ZMod p)) :
    (addViewOf env).is_real =
      ((AddChip.component (p := p)).rowInput env).is_real := by
  simp only [addViewOf, AddChip.rowView]

/-- The typed decoder's Add view is `addViewOf` at the row's physical environment — the descriptor's
retained circuit and its flat component agree by structure-literal projection. -/
theorem addViewOf_decodeRow (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    ((addChipDescriptor (p := p)).decodeRow data physical).view =
      addViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
/-- The descriptor's flat table is the bare Add component — again structure-literal projection. -/
theorem addChipDescriptor_table :
    (addChipDescriptor (p := p)).table = (AddChip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
/-- The Add descriptor's heterogeneous view is the native Add row view.  Keeping this projection
explicit lets decoder consumers cross the dependent descriptor boundary by rewriting rather than
normalizing the retained circuit. -/
theorem addChipDescriptor_view (inp : AddChip.Inputs (ZMod p))
    (cols : AddChip.Columns (ZMod p)) :
    (addChipDescriptor (p := p)).kind.view inp cols = AddChip.rowView inp cols := rfl

omit [Fact (2 ^ 25 < p)] in
/-- Add's circuit output as its explicit (structural) row — a `rfl` reduction of `circuit.output` over an
**opaque** `input`.  Applying it at a concrete decoded row is a symbolic rewrite, so the memory closed-form
below closes via `simp only [circuit_norm, …]` **without** unfolding the composed `main`/`circuit` at the
concrete row (the `whnf`-into-concrete blowup that used to force a raised ceiling — see Clean's
`doc/performance-problems.md` §"Keep hypothesis types folded", in-tree at
`.lake/packages/Clean/doc/performance-problems.md`). -/
theorem addChip_circuit_output_eq (input : Var AddChip.Inputs (ZMod p)) (offset : ℕ) :
    (AddChip.circuit (p := p)).output input offset =
      (⟨input.is_real, input.state, input.adapter,
         ⟨Vector.mapRange 4 fun i => var { index := offset + i }⟩⟩ :
        Var AddChip.Columns (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
/-- Add's completed output row is the evaluated symbolic output (definitional). -/
private theorem addChip_rowOutput_eq (env : Environment (ZMod p)) :
    (AddChip.component (p := p)).rowOutput env =
      Eval.eval env ((AddChip.circuit (p := p)).output (varFromOffset AddChip.Inputs 0)
        (size AddChip.Inputs)) := rfl

omit [Fact (2 ^ 25 < p)] in
/-- Scalar state projection of the completed Add view (the stable rewrite surface for bus proofs;
see `divRemViewOf_state` in `Grounding/RTypeChips`). -/
theorem addViewOf_state (env : Environment (ZMod p)) :
    (addViewOf env).state =
      (Eval.eval env (varFromOffset (F := ZMod p) AddChip.Inputs 0)).state := by
  simp only [addViewOf, AddChip.rowView, addChip_rowOutput_eq, addChip_circuit_output_eq,
    ProvableStruct.eval_eq_eval, AddChip.Columns.eval_state, AddChip.Inputs.eval_state]

omit [Fact (2 ^ 25 < p)] in
/-- Scalar adapter projection of the completed Add view. -/
theorem addViewOf_adapter (env : Environment (ZMod p)) :
    (addViewOf env).adapter =
      (Eval.eval env (varFromOffset (F := ZMod p) AddChip.Inputs 0)).adapter.toAdapterView := by
  simp only [addViewOf, AddChip.rowView, addChip_rowOutput_eq, addChip_circuit_output_eq,
    ProvableStruct.eval_eq_eval, AddChip.Columns.eval_adapter, AddChip.Inputs.eval_adapter]

omit [Fact (2 ^ 25 < p)] in
/-- Scalar selector projection of the completed Add view, in the symbolic evaluator spelling. -/
theorem addViewOf_isReal_eval (env : Environment (ZMod p)) :
    (addViewOf env).is_real =
      (Eval.eval env (varFromOffset (F := ZMod p) AddChip.Inputs 0)).is_real := by
  simp only [addViewOf, AddChip.rowView]
  rw [eval_varFromOffset_valueFromOffset AddChip.Inputs 0 env]
  rfl

omit [Fact (2 ^ 25 < p)] in
/-- Scalar destination-word projection of the completed Add view, in the exposed list's spelling. -/
theorem addViewOf_rdWrite (env : Environment (ZMod p)) :
    (addViewOf env).rdWrite =
      Eval.eval env
        (Vector.mapRange 4 fun i => (var { index := size AddChip.Inputs + i } : Expression (ZMod p))) := by
  simp only [addViewOf, AddChip.rowView, addChip_rowOutput_eq, addChip_circuit_output_eq,
    ProvableStruct.eval_eq_eval, AddChip.Columns.eval_add_operation,
    Circuits.Types.AddOperation.eval_value]

omit [Fact (2 ^ 25 < p)] in
/-- **Add's evaluated Memory interaction list**, in the canonical R-type message shapes over the
row view: the three read-prior pulls and the two read-backs + `op_a` write pushes, all gated by the
view's selector.  Evaluated once from the circuit's public exposed list. -/
theorem addChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (AddChip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      [memoryChannel.pulledIfValue (addViewOf env).is_real
         (rtypePriorMessage (addViewOf env) (addViewOf env).adapter.op_a
           (addViewOf env).adapter.op_a_memory),
       memoryChannel.pulledIfValue (addViewOf env).is_real
         (rtypePriorMessage (addViewOf env) ((addViewOf env).adapter.op_b[0])
           (addViewOf env).adapter.op_b_memory),
       memoryChannel.pushedIfValue (addViewOf env).is_real
         (rtypeReadBackMessage (addViewOf env) ((addViewOf env).adapter.op_b[0])
           (addViewOf env).adapter.op_b_memory 3),
       memoryChannel.pulledIfValue (addViewOf env).is_real
         (rtypePriorMessage (addViewOf env) ((addViewOf env).adapter.op_c[0])
           (addViewOf env).adapter.op_c_memory),
       memoryChannel.pushedIfValue (addViewOf env).is_real
         (rtypeReadBackMessage (addViewOf env) ((addViewOf env).adapter.op_c[0])
           (addViewOf env).adapter.op_c_memory 2),
       memoryChannel.pushedIfValue (addViewOf env).is_real
         (rtypeWriteMessage (addViewOf env))] := by
  rw [Operations.interactionValuesWith_eq_map, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval env)
      (((AddChip.main (varFromOffset AddChip.Inputs 0)).operations
        (size AddChip.Inputs)).interactionsWith (memoryChannel (p := p)).toRaw) = _
  rw [AddChip.interactionsWith_memory_eq]
  simp only [AddChip.exposedMemoryInteractions, List.map_cons,
    List.map_nil, Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]
  -- Project the view through the four scalar lemmas above BEFORE `circuit_norm`: normalising the
  -- whole output row here produced a proof term the kernel took 11 s to check (measured 2026-09-22).
  simp only [rtypePriorMessage, rtypeReadBackMessage, rtypeWriteMessage,
    addViewOf_state, addViewOf_adapter, addViewOf_isReal_eval, addViewOf_rdWrite,
    Circuits.Types.RTypeReader.toAdapterView, circuit_norm]

/-- Lift the raw evaluation to the proof-carrying typed decoder for any retained Add row. -/
theorem addChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addChipDescriptor (p := p)) :
    decoded.interactionsWith data (memoryChannel (p := p)) =
      [TypedInteraction.pulledIfValue memoryChannel (decoded.toChipRow data).view.is_real
         (rtypePriorMessage (decoded.toChipRow data).view
           (decoded.toChipRow data).view.adapter.op_a
           (decoded.toChipRow data).view.adapter.op_a_memory),
       TypedInteraction.pulledIfValue memoryChannel (decoded.toChipRow data).view.is_real
         (rtypePriorMessage (decoded.toChipRow data).view
           ((decoded.toChipRow data).view.adapter.op_b[0])
           (decoded.toChipRow data).view.adapter.op_b_memory),
       TypedInteraction.pushedIfValue memoryChannel (decoded.toChipRow data).view.is_real
         (rtypeReadBackMessage (decoded.toChipRow data).view
           ((decoded.toChipRow data).view.adapter.op_b[0])
           (decoded.toChipRow data).view.adapter.op_b_memory 3),
       TypedInteraction.pulledIfValue memoryChannel (decoded.toChipRow data).view.is_real
         (rtypePriorMessage (decoded.toChipRow data).view
           ((decoded.toChipRow data).view.adapter.op_c[0])
           (decoded.toChipRow data).view.adapter.op_c_memory),
       TypedInteraction.pushedIfValue memoryChannel (decoded.toChipRow data).view.is_real
         (rtypeReadBackMessage (decoded.toChipRow data).view
           ((decoded.toChipRow data).view.adapter.op_c[0])
           (decoded.toChipRow data).view.adapter.op_c_memory 2),
       TypedInteraction.pushedIfValue memoryChannel (decoded.toChipRow data).view.is_real
         (rtypeWriteMessage (decoded.toChipRow data).view)] := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = addChipDescriptor (p := p) := hchip
  subst hchip'
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw, DecodedInstructionRow.environment,
    DecodedInstructionRow.toChipRow, addViewOf_decodeRow, addChipDescriptor_table] using
    addChip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- Add instantiates the shared R-type six-pack contract. -/
theorem addChip_rtypeMemoryInteractionShape :
    RTypeMemoryInteractionShape (addChipDescriptor (p := p)) := by
  intro decoded data hchip
  simpa only [rtypeMemoryInteractions] using
    addChip_typedMemoryInteractions_eq decoded data hchip

/-! ### Consumed/produced lists at an active selector -/

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
/-- An active R-type six-pack consumes exactly its three read-prior messages. -/
private theorem consumedMessages_rtypeSix (m1 m2 b1 m3 b2 w : MemoryMsg (ZMod p)) :
    consumedMessages
      [TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 m1,
       TypedInteraction.pulledIfValue memoryChannel 1 m2,
       TypedInteraction.pushedIfValue memoryChannel 1 b1,
       TypedInteraction.pulledIfValue memoryChannel 1 m3,
       TypedInteraction.pushedIfValue memoryChannel 1 b2,
       TypedInteraction.pushedIfValue memoryChannel 1 w] = [m1, m2, m3] := by
  simp [consumedMessages, TypedInteraction.pulledIfValue, TypedInteraction.pushedIfValue,
    TypedInteraction.mult, TypedInteraction.message, Channel.pulledIfValue, Channel.pushedIfValue,
    ProvableType.fromElements_toElements]

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
/-- An active R-type six-pack produces exactly its two read-backs and its write. -/
private theorem producedMessages_rtypeSix (m1 m2 b1 m3 b2 w : MemoryMsg (ZMod p)) :
    producedMessages
      [TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 m1,
       TypedInteraction.pulledIfValue memoryChannel 1 m2,
       TypedInteraction.pushedIfValue memoryChannel 1 b1,
       TypedInteraction.pulledIfValue memoryChannel 1 m3,
       TypedInteraction.pushedIfValue memoryChannel 1 b2,
       TypedInteraction.pushedIfValue memoryChannel 1 w] = [b1, b2, w] := by
  simp [producedMessages, TypedInteraction.pulledIfValue, TypedInteraction.pushedIfValue,
    TypedInteraction.mult, TypedInteraction.message, Channel.pulledIfValue, Channel.pushedIfValue,
    ProvableType.fromElements_toElements]

/-- A canonical active R-type six-pack consumes exactly its three prior register records. -/
theorem consumedMemoryMessages_eq_of_rtypeShape {chip : SupportedChip p}
    (shape : RTypeMemoryInteractionShape chip) (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.consumedMemoryMessages data =
      [rtypePriorMessage (decoded.toChipRow data).view
         (decoded.toChipRow data).view.adapter.op_a
         (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
         (decoded.toChipRow data).view.adapter.op_b[0]
         (decoded.toChipRow data).view.adapter.op_b_memory,
       rtypePriorMessage (decoded.toChipRow data).view
         (decoded.toChipRow data).view.adapter.op_c[0]
         (decoded.toChipRow data).view.adapter.op_c_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [shape decoded data hchip]
  unfold rtypeMemoryInteractions
  rw [real]
  exact consumedMessages_rtypeSix _ _ _ _ _ _

/-- A canonical active R-type six-pack produces its two source read-backs and destination write. -/
theorem producedMemoryMessages_eq_of_rtypeShape {chip : SupportedChip p}
    (shape : RTypeMemoryInteractionShape chip) (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.producedMemoryMessages data =
      [rtypeReadBackMessage (decoded.toChipRow data).view
         (decoded.toChipRow data).view.adapter.op_b[0]
         (decoded.toChipRow data).view.adapter.op_b_memory 3,
       rtypeReadBackMessage (decoded.toChipRow data).view
         (decoded.toChipRow data).view.adapter.op_c[0]
         (decoded.toChipRow data).view.adapter.op_c_memory 2,
       rtypeWriteMessage (decoded.toChipRow data).view] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [shape decoded data hchip]
  unfold rtypeMemoryInteractions
  rw [real]
  exact producedMessages_rtypeSix _ _ _ _ _ _

/-- The six-pack itself supplies both exact register-source pull witnesses. -/
theorem registerOperandPullShape_of_rtypeShape {chip : SupportedChip p}
    (shape : RTypeMemoryInteractionShape chip) :
    DecodedInstructionRow.RegisterOperandPullShape chip := by
  constructor
  · intro data physical program state
    dsimp only
    intro ready _constraints real index immediate indexEq
    let decoded : DecodedInstructionRow p := ⟨chip, physical⟩
    let view := (decoded.toChipRow data).view
    have consumed := consumedMemoryMessages_eq_of_rtypeShape shape decoded data rfl real
    let message := rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory
    refine ⟨message, ?_, ?_, rfl⟩
    · change message ∈ decoded.consumedMemoryMessages data
      rw [consumed]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact Semantics.MemoryMsg.locOf_register message index indexEq rfl rfl
  · intro data physical program state
    dsimp only
    intro ready _constraints real index immediate indexEq
    let decoded : DecodedInstructionRow p := ⟨chip, physical⟩
    let view := (decoded.toChipRow data).view
    have consumed := consumedMemoryMessages_eq_of_rtypeShape shape decoded data rfl real
    let message := rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory
    refine ⟨message, ?_, ?_, rfl⟩
    · change message ∈ decoded.consumedMemoryMessages data
      rw [consumed]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact Semantics.MemoryMsg.locOf_register message index indexEq rfl rfl

/-- An active decoded Add row's consumed Memory messages, in view form. -/
theorem addChip_consumedMemoryMessages_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addChipDescriptor (p := p))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.consumedMemoryMessages data =
      [rtypePriorMessage (decoded.toChipRow data).view
         (decoded.toChipRow data).view.adapter.op_a
         (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_b[0])
         (decoded.toChipRow data).view.adapter.op_b_memory,
       rtypePriorMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_c[0])
         (decoded.toChipRow data).view.adapter.op_c_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [addChip_typedMemoryInteractions_eq decoded data hchip, real]
  exact consumedMessages_rtypeSix _ _ _ _ _ _

/-- An active decoded Add row's produced Memory messages, in view form. -/
theorem addChip_producedMemoryMessages_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addChipDescriptor (p := p))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.producedMemoryMessages data =
      [rtypeReadBackMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_b[0])
         (decoded.toChipRow data).view.adapter.op_b_memory 3,
       rtypeReadBackMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_c[0])
         (decoded.toChipRow data).view.adapter.op_c_memory 2,
       rtypeWriteMessage (decoded.toChipRow data).view] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [addChip_typedMemoryInteractions_eq decoded data hchip, real]
  exact producedMessages_rtypeSix _ _ _ _ _ _

/-! ### The remaining wiring inputs from the audited surfaces -/

/-- The clock byte bounds of an Add row's view, from the finished Byte channel and the retained
CPU-reader contract. -/
theorem addChip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = addChipDescriptor (p := p) := hchip
  subst hchip'
  exact viewClockBounds_of_cpuStateContract (AddChip.circuit (p := p)) AddChip.generation AddChip.rowView
    AddChip.cpuStateTimeContract data physical guarantees real

/-- The exact R-type reader input retained by `AddChip.main`.  Keeping this construction opaque and
crossing its scalar spellings with the `rfl` lemmas below prevents the elaborator from normalizing a
large nested `Var RTypeReader.Inputs` merely to read one field. -/
@[expose] def addChipRTypeInput (input : Var AddChip.Inputs (ZMod p)) (offset : ℕ) :
    Var Readers.RTypeReader.Inputs (ZMod p) :=
  let value : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + i }
  ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
    input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc, 0,
    value[0], value[1], value[2], value[3]⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
@[circuit_norm] theorem addChipRTypeInput_isReal
    (input : Var AddChip.Inputs (ZMod p)) (offset : ℕ) :
    (addChipRTypeInput input offset).is_real = input.is_real := rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
@[circuit_norm] theorem addChipRTypeInput_adapter
    (input : Var AddChip.Inputs (ZMod p)) (offset : ℕ) :
    (addChipRTypeInput input offset).cols = input.adapter := rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
@[circuit_norm] theorem addChipRTypeInput_clkLow
    (input : Var AddChip.Inputs (ZMod p)) (offset : ℕ) :
    (addChipRTypeInput input offset).clk_low =
      input.state.clk_0_16 + input.state.clk_16_24 * 65536 := rfl

omit [Fact (2 ^ 25 < p)] in
/-- Add's retained R-type reader, expressed through the family-level scalar timestamp contract. -/
theorem AddChip.rtypeTimestampContract :
    CircuitRTypeTimestampContract (p := p) (AddChip.circuit (p := p)) AddChip.rowView := by
  let input : Var AddChip.Inputs (ZMod p) := varFromOffset AddChip.Inputs 0
  let offset := size AddChip.Inputs
  let readerInput : Var Readers.RTypeReader.Inputs (ZMod p) := addChipRTypeInput input offset
  refine ⟨offset + 4, readerInput, ?_, ?_⟩
  · simp only [input, offset, readerInput, addChipRTypeInput, AddChip.circuit, AddChip.main,
      Readers.RTypeReader.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, offset, readerInput, addChipRTypeInput, AddChip.circuit, AddChip.rowView,
        Circuits.Types.RTypeReader.toAdapterView, circuit_norm]

/-- An active Add row's three register timestamp decompositions come entirely from its finished
Byte-channel guarantees.  This is the chip-level navigation from the retained R-type reader to the
independent semantic row; unlike the chip `Spec`, it requires no Memory pull currency. -/
theorem addChip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RTypeTimestampBounds (decoded.toChipRow data).view := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = addChipDescriptor (p := p) := hchip
  subst hchip'
  exact rtypeTimestampBounds_of_contract AddChip.circuit AddChip.generation AddChip.rowView
    AddChip.rtypeTimestampContract data physical guarantees real

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- The reader's decode bound `op_a < 32`, read off the chip `Spec`'s composed R-type contract. -/
theorem addChip_opa_lt (inp : AddChip.Inputs (ZMod p)) (cols : AddChip.Columns (ZMod p))
    (data : ProverData (ZMod p)) (real : inp.is_real = 1)
    (spec : AddChip.Spec inp cols data) :
    (AddChip.rowView inp cols).adapter.op_a.val < 32 := by
  obtain ⟨hrspec, -, -⟩ := spec
  obtain ⟨-, -, -, -, -, hbounds, -⟩ := hrspec
  exact (hbounds real).1

/-- The row's own push `Requirements`, from the same open-inputs seam that yields `chipSpec`: the
finished Byte/Program channels, the vacuous State channel, and the grounded Memory guarantees make
`Component.weakSoundness` fire, and its second half is exactly the interaction requirements. -/
theorem fullRequirements_of_openSoundnessInputs
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    (decoded : DecodedInstructionRow p)
    (decodedMem : decoded ∈ decodedInstructionRows (p := p) witness.tables)
    (openInputs : DecodedRowOpenSoundnessInputs decoded witness.data) :
    decoded.chip.table.operations.FullRequirements (decoded.environment witness.data) :=
  (decodedRowStaticInputs_of_witness witness constraints balanced decoded decodedMem).fullRequirements openInputs

/-- Every produced Memory message of a row with proved push requirements is a well-formed `U64` —
in particular the `op_a` write value's range check reaches the wiring. -/
theorem producedMemoryMessages_isU64_of_fullRequirements (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (requirements : decoded.chip.table.operations.FullRequirements
      (decoded.environment data)) :
    ∀ m ∈ decoded.producedMemoryMessages data, MemoryMsg.isU64 m := by
  intro m hm
  unfold DecodedInstructionRow.producedMemoryMessages producedMessages at hm
  obtain ⟨interaction, hfilter, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hmem, hpos⟩ := List.mem_filter.mp hfilter
  simp only [decide_eq_true_eq] at hpos
  have rawReq : interaction.raw.Requirements (decoded.environment data).data := by
    unfold DecodedInstructionRow.interactionsWith typedInteractionValuesWith at hmem
    obtain ⟨⟨abstract, amem⟩, -, rfl⟩ := List.mem_map.mp hmem
    exact requirements abstract (List.mem_of_mem_filter amem)
  -- G1: the guarantee is now the pair `isU64 ∧ ClkBound`; the wiring wants only the value half.
  exact (interaction.guarantee_of_requirements (decoded.environment data).data rawReq hpos.1
    (by rw [hpos.2]; exact one_ne_zero)).1

/-! ### The wiring corollary and the end-to-end demo -/

/-- Assemble a decoded row's `RowWiring` from the R-type shape lemma and its exact Memory lists. -/
theorem rowWiring_rtype_of_decoded (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (commit_eq : (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (write_isU64 : Word.isU64 (decoded.toChipRow data).view.rdWrite)
    (consumed_eq : decoded.consumedMemoryMessages data =
      [rtypePriorMessage (decoded.toChipRow data).view
         (decoded.toChipRow data).view.adapter.op_a
         (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_b[0])
         (decoded.toChipRow data).view.adapter.op_b_memory,
       rtypePriorMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_c[0])
         (decoded.toChipRow data).view.adapter.op_c_memory])
    (produced_eq : decoded.producedMemoryMessages data =
      [rtypeReadBackMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_b[0])
         (decoded.toChipRow data).view.adapter.op_b_memory 3,
       rtypeReadBackMessage (decoded.toChipRow data).view
         ((decoded.toChipRow data).view.adapter.op_c[0])
         (decoded.toChipRow data).view.adapter.op_c_memory 2,
       rtypeWriteMessage (decoded.toChipRow data).view]) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  refine rowWiring_rtype bounds commit_eq opa_lt write_isU64 rfl rfl ?_ ?_
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed_eq]
    rfl
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
    exact produced_eq

-- (The former Add-specific `addRow_engineFacts` validation instance was retired with the D0
-- conditional-feed refactor: `engineFacts_of_kind` now takes currency-`wiringOf`/`specOf` builders,
-- and the generic bundle consumer `ChipGroundingContracts.engineFacts` supersedes it.)

/-- **The R-type aligned-carrier constructor** (the `AlignedCarrier` sibling of
`rowWiring_rtype_of_decoded`): a genuine decoded six-pack row's `ordinaryRowFacts` feed `rowAligned_rtype`.
The three operand-index bounds come from Program decoding, while `timestampBounds` comes solely from
the retained R-type reader's Byte guarantees.  The received prior-record `ClkBound`s remain conditional
inputs to the final slot implication and are supplied later by the memory grounding walk. -/
theorem rowAligned_rtype_of_shape {chip : SupportedChip p}
    (shape : RTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (timestampBounds : RTypeTimestampBounds (decoded.toChipRow data).view)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : ((decoded.toChipRow data).view.adapter.op_b[0]).val < 32)
    (opc_lt : ((decoded.toChipRow data).view.adapter.op_c[0]).val < 32) :
    AlignsWith (alignedOf (decoded.ordinaryRowFacts data)
        (rtypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data)))
        (decoded.ordinaryRowFacts data) ∧
      (∀ tc ∈ rtypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data),
        TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts data).statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((rtypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data)).filter
          (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ rtypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data),
        SP1Clean.Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ rtypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data),
        SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  have consumed_eq := consumedMemoryMessages_eq_of_rtypeShape shape decoded data hchip real
  have produced_eq := producedMemoryMessages_eq_of_rtypeShape shape decoded data hchip real
  obtain ⟨hts_a, hts_b, hts_c⟩ := timestampBounds
  -- The conditional `slot` combines the Byte-derived local timestamp bounds with the pulled
  -- record's received `ClkBound`; neither side assumes the conclusion of the grounding walk.
  have hslots : ∀ tc ∈ rtypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data),
      SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
      (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
        MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
    intro tc htc hclk _
    simp only [rtypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk hts_c rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk hts_b rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk hts_a rfl rfl rfl
  refine rowAligned_rtype bounds real opa_lt opb_lt opc_lt rfl ?_ ?_ hslots
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed_eq]
    rfl
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
    exact produced_eq

end AddAnchor

/-! ## R-type family: Sub -/

section SubAnchor

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The Sub instruction descriptor (entry 3 of `supportedChips`). -/
@[expose] def subChipDescriptor : SupportedChip p :=
  ⟨.sub, SubChip.kind, SubChip.circuit, SubChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
@[expose] noncomputable def subViewOf (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  SubChip.rowView ((SubChip.component (p := p)).rowInput env)
    ((SubChip.component (p := p)).rowOutput env)

private theorem subViewOf_decodeRow (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    ((subChipDescriptor (p := p)).decodeRow data physical).view =
      subViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem subChipDescriptor_table :
    (subChipDescriptor (p := p)).table =
      (SubChip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem subChip_circuit_output_eq (input : Var SubChip.Inputs (ZMod p)) (offset : ℕ) :
    (SubChip.circuit (p := p)).output input offset =
      (⟨input.is_real, input.state, input.adapter,
         ⟨Vector.mapRange 4 fun i => var { index := offset + i }⟩⟩ :
        Var SubChip.Columns (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
/-- Sub's completed output row is the evaluated symbolic output (definitional). -/
private theorem subChip_rowOutput_eq (env : Environment (ZMod p)) :
    (SubChip.component (p := p)).rowOutput env =
      Eval.eval env ((SubChip.circuit (p := p)).output (varFromOffset SubChip.Inputs 0)
        (size SubChip.Inputs)) := rfl

omit [Fact (2 ^ 25 < p)] in
/-- Scalar state projection of the completed Sub view (the stable rewrite surface for bus proofs;
see `divRemViewOf_state` in `Grounding/RTypeChips`). -/
theorem subViewOf_state (env : Environment (ZMod p)) :
    (subViewOf env).state =
      (Eval.eval env (varFromOffset (F := ZMod p) SubChip.Inputs 0)).state := by
  simp only [subViewOf, SubChip.rowView, subChip_rowOutput_eq, subChip_circuit_output_eq,
    ProvableStruct.eval_eq_eval, SubChip.Columns.eval_state, SubChip.Inputs.eval_state]

omit [Fact (2 ^ 25 < p)] in
/-- Scalar adapter projection of the completed Sub view. -/
theorem subViewOf_adapter (env : Environment (ZMod p)) :
    (subViewOf env).adapter =
      (Eval.eval env (varFromOffset (F := ZMod p) SubChip.Inputs 0)).adapter.toAdapterView := by
  simp only [subViewOf, SubChip.rowView, subChip_rowOutput_eq, subChip_circuit_output_eq,
    ProvableStruct.eval_eq_eval, SubChip.Columns.eval_adapter, SubChip.Inputs.eval_adapter]

omit [Fact (2 ^ 25 < p)] in
/-- Scalar selector projection of the completed Sub view, in the symbolic evaluator spelling. -/
theorem subViewOf_isReal_eval (env : Environment (ZMod p)) :
    (subViewOf env).is_real =
      (Eval.eval env (varFromOffset (F := ZMod p) SubChip.Inputs 0)).is_real := by
  simp only [subViewOf, SubChip.rowView]
  rw [eval_varFromOffset_valueFromOffset SubChip.Inputs 0 env]
  rfl

omit [Fact (2 ^ 25 < p)] in
/-- Scalar destination-word projection of the completed Sub view, in the exposed list's spelling. -/
theorem subViewOf_rdWrite (env : Environment (ZMod p)) :
    (subViewOf env).rdWrite =
      Eval.eval env
        (Vector.mapRange 4 fun i => (var { index := size SubChip.Inputs + i } : Expression (ZMod p))) := by
  simp only [subViewOf, SubChip.rowView, subChip_rowOutput_eq, subChip_circuit_output_eq,
    ProvableStruct.eval_eq_eval, SubChip.Columns.eval_sub_operation,
    SubOperation.Columns.eval_value]

omit [Fact (2 ^ 25 < p)] in
/-- Sub's public exposed Memory list evaluates to the common R-type six-pack. -/
theorem subChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (SubChip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (rtypeMemoryInteractions (subViewOf env)).map TypedInteraction.raw := by
  rw [Operations.interactionValuesWith_eq_map, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval env)
      (((SubChip.main (varFromOffset SubChip.Inputs 0)).operations
        (size SubChip.Inputs)).interactionsWith (memoryChannel (p := p)).toRaw) = _
  rw [SubChip.interactionsWith_memory_eq]
  simp only [SubChip.exposedMemoryInteractions, rtypeMemoryInteractions, List.map_cons,
    List.map_nil, TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw, Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]
  -- Project the view through the four scalar lemmas above BEFORE `circuit_norm`: normalising the
  -- whole output row here produced a proof term the kernel took 11 s to check (measured 2026-09-22).
  simp only [rtypePriorMessage, rtypeReadBackMessage, rtypeWriteMessage,
    subViewOf_state, subViewOf_adapter, subViewOf_isReal_eval, subViewOf_rdWrite,
    Circuits.Types.RTypeReader.toAdapterView, circuit_norm]

/-- Lift Sub's raw evaluated six-pack to the typed decoded-row adapter. -/
theorem subChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = subChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      rtypeMemoryInteractions (decoded.toChipRow data).view := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = subChipDescriptor (p := p) := hchip
  subst hchip'
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment, DecodedInstructionRow.toChipRow,
    subViewOf_decodeRow, subChipDescriptor_table] using
    subChip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- Sub instantiates the shared R-type six-pack contract. -/
theorem subChip_rtypeMemoryInteractionShape :
    RTypeMemoryInteractionShape (subChipDescriptor (p := p)) :=
  subChip_typedMemoryInteractions_eq

/-- The exact R-type reader input retained by `SubChip.main`. -/
@[expose] def subChipRTypeInput (input : Var SubChip.Inputs (ZMod p)) (offset : ℕ) :
    Var Readers.RTypeReader.Inputs (ZMod p) :=
  let value : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + i }
  ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
    input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc, 2,
    value[0], value[1], value[2], value[3]⟩

omit [Fact (2 ^ 25 < p)] in
/-- Sub's retained R-type reader, through the family scalar timestamp contract. -/
theorem SubChip.rtypeTimestampContract :
    CircuitRTypeTimestampContract (p := p) (SubChip.circuit (p := p)) SubChip.rowView := by
  let input : Var SubChip.Inputs (ZMod p) := varFromOffset SubChip.Inputs 0
  let offset := size SubChip.Inputs
  let readerInput : Var Readers.RTypeReader.Inputs (ZMod p) := subChipRTypeInput input offset
  refine ⟨offset + 4, readerInput, ?_, ?_⟩
  · simp only [input, offset, readerInput, subChipRTypeInput, SubChip.circuit, SubChip.main,
      Readers.RTypeReader.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, offset, readerInput, subChipRTypeInput, SubChip.circuit, SubChip.rowView,
        Circuits.Types.RTypeReader.toAdapterView, circuit_norm]

/-- Finished Byte guarantees bound Sub's view clock limbs. -/
theorem subChip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = subChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = subChipDescriptor (p := p) := hchip
  subst hchip'
  exact viewClockBounds_of_cpuStateContract (SubChip.circuit (p := p)) SubChip.generation SubChip.rowView
    SubChip.cpuStateTimeContract data physical guarantees real

/-- Finished Byte guarantees supply Sub's three timestamp decompositions. -/
theorem subChip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = subChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RTypeTimestampBounds (decoded.toChipRow data).view := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = subChipDescriptor (p := p) := hchip
  subst hchip'
  exact rtypeTimestampBounds_of_contract SubChip.circuit SubChip.generation SubChip.rowView
    SubChip.rtypeTimestampContract data physical guarantees real

end SubAnchor

end SP1Clean.Soundness
