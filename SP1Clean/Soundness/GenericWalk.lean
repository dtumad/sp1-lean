module

public import SP1Clean.Soundness.TimedGrounding
public import SP1ToMathlib.RankedGrounding
public import SP1Clean.Semantics.Transition.GenericTruth
import SP1Clean.Semantics.Transition.EventTime

/-! # The grounding walk

`walk_ordered` threads a semantic invariant and the live memory frontier along a
State walk. Both execution carriers already supply this walk. For an unordered
batch, `walk_with_invariant` derives the order from exact endpoint balance and
strict clock progress. It permutes the per-location ledgers once.

Both results use a general trajectory and timeline. An instruction takes at
least eight ticks. The same lower bound admits a 264-tick syscall. -/

public section

namespace SP1Clean.Soundness.TimedGrounding

open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-! ## The remaining Sail bridges -/

omit [Fact (2 ^ 17 < p)] in
/-- `pull_clkBound_of_balance` over the trajectory. Its only use of the frontier is the
`ClkBound` projection, which is trajectory-independent, so the generalization is a rename. -/
lemma pull_clkBound_of_balance {traj : Trajectory} {initial : SailState} {tl : Timeline} {t : ℕ}
    {rows : List (RowFacts p)} {live finM : MemLoc → Option (MemoryMsg (ZMod p))}
    (h_ok : ∀ r ∈ rows, RowOKCore r)
    (h_live : LiveOK traj initial tl t live)
    (h_mbal : ∀ loc : MemLoc, optMS (live loc) + pushesAt rows loc
      = optMS (finM loc) + pullsAt rows loc)
    {r : RowFacts p} (hr : r ∈ rows) {mp : MemoryMsg (ZMod p) × ℕ} (hmp : mp ∈ r.memPulls) :
    SP1Clean.Channels.MemoryMsg.ClkBound mp.1 := by
  have hmp1_in : mp.1 ∈ rowPullsAt r (MemoryMsg.locOf mp.1) := by
    rw [rowPullsAt]; exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨mp, hmp, rfl⟩, by simp⟩
  have hmem_pull : mp.1 ∈ pullsAt rows (MemoryMsg.locOf mp.1) := by
    rw [pullsAt]; exact (mem_listSum_map _ rows mp.1).mpr ⟨r, hr, Multiset.mem_coe.mpr hmp1_in⟩
  have hmem_lhs : mp.1 ∈ optMS (live (MemoryMsg.locOf mp.1))
      + pushesAt rows (MemoryMsg.locOf mp.1) := by
    rw [h_mbal (MemoryMsg.locOf mp.1)]; exact Multiset.mem_add.mpr (Or.inr hmem_pull)
  rcases Multiset.mem_add.mp hmem_lhs with hlive_mem | hpush_mem
  · cases hlv : live (MemoryMsg.locOf mp.1) with
    | none => rw [hlv] at hlive_mem; simp at hlive_mem
    | some m' =>
      rw [hlv, optMS_some, Multiset.mem_singleton] at hlive_mem
      rw [hlive_mem]
      exact (h_live (MemoryMsg.locOf mp.1) m' hlv).2.1.2.1
  · rw [pushesAt] at hpush_mem
    obtain ⟨r', hr'_mem, hm'⟩ := (mem_listSum_map _ rows mp.1).mp hpush_mem
    exact (h_ok r' hr'_mem).pushClkBound mp.1
      (List.mem_of_mem_filter (Multiset.mem_coe.mp hm'))

/-! ## The epoch readers and shift lemmas, over the trajectory

Nothing in them inspects how a step was taken: they are pure window arithmetic over the timeline. -/

omit [Fact (2 ^ 17 < p)] in
/-- `microValue` at a register in the pre-write region of window `n`. -/
lemma microValue_reg_pre {traj : Trajectory} {s0 : SailState} {tl : Timeline}
    {i : BitVec 5} {n τ : ℕ}
    (hlo : tl.start n ≤ τ) (hhi : τ < tl.start n + 4) :
    microValue traj s0 tl (MemLoc.reg i) τ
      = (traj n).bind (locContent · (MemLoc.reg i)) := by
  have h0 : tl.start 0 ≤ tl.start n := tl.strictMono_start.monotone (Nat.zero_le n)
  have hgap := tl.gap n
  unfold microValue
  rw [ite_eq_right (by omega), tl.stepOf_eq hlo (by omega)]
  have hpre : ¬ regEffectOffset ≤ τ - tl.start n := by
    simp only [regEffectOffset]; omega
  simp [hpre]

omit [Fact (2 ^ 17 < p)] in
/-- `microValue` at a register in the post-write region of window `n` — extending through the
pre-write region of window `n + 1`. -/
lemma microValue_reg_post {traj : Trajectory} {s0 : SailState} {tl : Timeline}
    {i : BitVec 5} {n τ : ℕ}
    (hlo : tl.start n + 4 ≤ τ) (hhi : τ < tl.start (n + 1) + 4) :
    microValue traj s0 tl (MemLoc.reg i) τ
      = (traj (n + 1)).bind (locContent · (MemLoc.reg i)) := by
  have h0 : tl.start 0 ≤ tl.start n := tl.strictMono_start.monotone (Nat.zero_le n)
  have hgap := tl.gap n
  have hgap' := tl.gap (n + 1)
  unfold microValue
  by_cases hwin : τ < tl.start (n + 1)
  · rw [ite_eq_right (by omega), tl.stepOf_eq (by omega) hwin]
    have hpost : regEffectOffset ≤ τ - tl.start n := by
      simp only [regEffectOffset]; omega
    simp [hpost]
  · rw [ite_eq_right (by omega), tl.stepOf_eq (n := n + 1) (by omega) (by omega)]
    have hpre : ¬ regEffectOffset ≤ τ - tl.start (n + 1) := by
      simp only [regEffectOffset]; omega
    simp [hpre]

omit [Fact (2 ^ 17 < p)] in
/-- `microValue` at a RAM cell at the pre-effect point of window `n` (exactly its start). -/
lemma microValue_ram_pre {traj : Trajectory} {s0 : SailState} {tl : Timeline}
    {cell : RamCell} {n τ : ℕ}
    (hlo : tl.start n ≤ τ) (hhi : τ < tl.start n + 1) :
    microValue traj s0 tl (MemLoc.ram cell) τ
      = (traj n).bind (locContent · (MemLoc.ram cell)) := by
  have h0 : tl.start 0 ≤ tl.start n := tl.strictMono_start.monotone (Nat.zero_le n)
  have hgap := tl.gap n
  unfold microValue
  rw [ite_eq_right (by omega), tl.stepOf_eq hlo (by omega)]
  have hpre : ¬ ramEffectOffset ≤ τ - tl.start n := by
    simp only [ramEffectOffset]; omega
  simp [hpre]

omit [Fact (2 ^ 17 < p)] in
/-- `microValue` at a RAM cell in the post-effect region of window `n` — extending through the
pre-effect point of window `n + 1`. -/
lemma microValue_ram_post {traj : Trajectory} {s0 : SailState} {tl : Timeline}
    {cell : RamCell} {n τ : ℕ}
    (hlo : tl.start n + 1 ≤ τ) (hhi : τ < tl.start (n + 1) + 1) :
    microValue traj s0 tl (MemLoc.ram cell) τ
      = (traj (n + 1)).bind (locContent · (MemLoc.ram cell)) := by
  have h0 : tl.start 0 ≤ tl.start n := tl.strictMono_start.monotone (Nat.zero_le n)
  have hgap := tl.gap n
  have hgap' := tl.gap (n + 1)
  unfold microValue
  by_cases hwin : τ < tl.start (n + 1)
  · rw [ite_eq_right (by omega), tl.stepOf_eq (by omega) hwin]
    have hpost : ramEffectOffset ≤ τ - tl.start n := by
      simp only [ramEffectOffset]; omega
    simp [hpost]
  · rw [ite_eq_right (by omega), tl.stepOf_eq (n := n + 1) (by omega) (by omega)]
    have hpre : ¬ ramEffectOffset ≤ τ - tl.start (n + 1) := by
      simp only [ramEffectOffset]; omega
    simp [hpre]

omit [Fact (2 ^ 17 < p)] in
/-- **Intra-epoch shift, register form** of `localValueAt_shift`. -/
lemma localValueAt_shift_reg {traj : Trajectory} {initial : SailState} {tl : Timeline}
    {i : BitVec 5} {v : Word (ZMod p)} {n τ τ' : ℕ}
    (hwin : (tl.start n ≤ τ ∧ τ < tl.start n + 4 ∧ tl.start n ≤ τ' ∧ τ' < tl.start n + 4) ∨
            (tl.start n + 4 ≤ τ ∧ τ < tl.start (n + 1) + 4 ∧
             tl.start n + 4 ≤ τ' ∧ τ' < tl.start (n + 1) + 4))
    (h : LocalValueAt traj initial tl (MemLoc.reg i) τ v) :
    LocalValueAt traj initial tl (MemLoc.reg i) τ' v := by
  unfold LocalValueAt at h ⊢
  rcases hwin with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rwa [microValue_reg_pre h3 h4, ← microValue_reg_pre h1 h2]
  · rwa [microValue_reg_post h3 h4, ← microValue_reg_post h1 h2]

omit [Fact (2 ^ 17 < p)] in
/-- **Intra-epoch shift, RAM form** of `localValueAt_shift_ram`. -/
lemma localValueAt_shift_ram {traj : Trajectory} {initial : SailState} {tl : Timeline}
    {cell : RamCell} {v : Word (ZMod p)} {n τ τ' : ℕ}
    (hwin : (tl.start n ≤ τ ∧ τ < tl.start n + 1 ∧ tl.start n ≤ τ' ∧ τ' < tl.start n + 1) ∨
            (tl.start n + 1 ≤ τ ∧ τ < tl.start (n + 1) + 1 ∧
             tl.start n + 1 ≤ τ' ∧ τ' < tl.start (n + 1) + 1))
    (h : LocalValueAt traj initial tl (MemLoc.ram cell) τ v) :
    LocalValueAt traj initial tl (MemLoc.ram cell) τ' v := by
  unfold LocalValueAt at h ⊢
  rcases hwin with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rwa [microValue_ram_pre h3 h4, ← microValue_ram_pre h1 h2]
  · rwa [microValue_ram_post h3 h4, ← microValue_ram_post h1 h2]

omit [Fact (2 ^ 17 < p)] in
/-- **Read-window shift, location-generic form** of `localValueAt_shift_window`. -/
lemma localValueAt_shift_window {traj : Trajectory} {initial : SailState} {tl : Timeline} (loc : MemLoc)
    {v : Word (ZMod p)} {n τ τ' : ℕ}
    (hlo : tl.start n ≤ τ) (hhi : τ ≤ tl.start n + readWindow loc)
    (hlo' : tl.start n ≤ τ') (hhi' : τ' ≤ tl.start n + readWindow loc)
    (h : LocalValueAt traj initial tl loc τ v) :
    LocalValueAt traj initial tl loc τ' v := by
  cases loc with
  | reg i =>
    rw [readWindow_reg] at hhi hhi'
    exact localValueAt_shift_reg (Or.inl ⟨hlo, by omega, hlo', by omega⟩) h
  | ram a =>
    rw [readWindow_ram] at hhi hhi'
    exact localValueAt_shift_ram (Or.inl ⟨hlo, by omega, hlo', by omega⟩) h

omit [Fact (2 ^ 17 < p)] in
/-- **Currency at a window start**, location-generic. At `tl.start n` every location is still
pre-effect — offset `0` is below both `regEffectOffset` and `ramEffectOffset` — so a
`LocalValueAt` fact there *is* the trajectory state's content at that location.
An ordinary row's step fact uses only this, never the chip's `advance` directly, which needs the
state alone. -/
lemma localValueAt_stepStart_iff {traj : Trajectory} {initial state : SailState} {tl : Timeline}
    {loc : MemLoc} {v : Word (ZMod p)} {n : ℕ} (htraj : traj n = some state) :
    LocalValueAt traj initial tl loc (tl.start n) v ↔
      locContent state loc = some (Word.toBitVec64 v) := by
  unfold LocalValueAt
  cases loc with
  | reg i => rw [microValue_reg_pre (n := n) le_rfl (by omega), htraj, Option.bind_some]
  | ram a => rw [microValue_ram_pre (n := n) le_rfl (by omega), htraj, Option.bind_some]

omit [Fact (2 ^ 17 < p)] in
/-- **A register read anywhere in the pre-write half reads the step's own state.** The generalization
of `localValueAt_stepStart_iff` off the exact window start: any offset below `regEffectOffset` is
still pre-write, which is what lets a syscall row's `op_b`/`op_c` reads at `+3` and `+2` speak about
the state its `op_a` read at `+0` does. -/
lemma localValueAt_regRead_of_traj {traj : Trajectory} {initial state : SailState}
    {tl : Timeline} {i : BitVec 5} {v : Word (ZMod p)} {n k : ℕ}
    (htraj : traj n = some state) (hk : k < 4)
    (h : LocalValueAt traj initial tl (MemLoc.reg i) (tl.start n + k) v) :
    state.get_reg? i = some (Word.toBitVec64 v) := by
  unfold LocalValueAt at h
  rw [microValue_reg_pre (n := n) (by omega) (by omega), htraj, Option.bind_some] at h
  exact h

/-! ## The value-aligned carrier exchange, over any trajectory

`RowWiring.readTime` pins every pull to the row's window start, so it holds at the **ordinary**
carrier and not at the aligned one — which is why an instruction row's step and frame facts are
proved at the ordinary carrier and then transported.  The Sail transports
(`localStepFact_valueAligned_of_ordinary` and its frame twin) already exist; these are their
trajectory-indexed forms, and they are what let the mixed walk consume an instruction row at the
same carrier a syscall row uses. -/

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- `LocalStateTruth` is a function of the message's ℕ time and 64-bit pc image. -/
theorem localStateTruth_congr {program : GuestProgram} {traj : Trajectory} {tl : Timeline}
    {m m' : StateMsg (ZMod p)}
    (ht : StateMsg.timeNat m' = StateMsg.timeNat m)
    (hpc : StateMsg.pcBits m' = StateMsg.pcBits m)
    (h : LocalStateTruth program traj tl m) :
    LocalStateTruth program traj tl m' := by
  obtain ⟨n, state, htraj, htime, hpcEq, hrom, hcfg⟩ := h
  refine ⟨n, state, htraj, by rw [ht]; exact htime, ?_, hrom, hcfg⟩
  rw [show pcBits m'.pc0 m'.pc1 m'.pc2 = pcBits m.pc0 m.pc1 m.pc2 from hpc]
  exact hpcEq

/-! ## Grounding in execution order -/

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- No later row can have pushed a record in a previous window. -/
private theorem push_ge_start {head fin : StateMsg (ZMod p)} {rows : List (RowFacts p)}
    (path : Multiset.Walk.IsWalk (fun r => (r.statePull, r.statePush)) head fin rows)
    (ok : ∀ r ∈ rows, RowOKCore r) (loc : MemLoc) (m : MemoryMsg (ZMod p))
    (member : m ∈ pushesAt rows loc) : StateMsg.timeNat head ≤ MemoryMsg.timeNat m := by
  have starts := path.invariant (fun state => StateMsg.timeNat head ≤ StateMsg.timeNat state)
    (le_refl _) (fun r hr before => le_trans before (le_trans (Nat.le_add_right _ 8) (ok r hr).timeGap))
  rw [pushesAt, mem_listSum_map] at member
  obtain ⟨r, hr, hm⟩ := member
  exact le_trans (starts.2 r hr)
    (pushTimeGe_core (ok r hr) (List.mem_of_mem_filter (Multiset.mem_coe.mp hm)))

omit [Fact (2 ^ 17 < p)] in
/-- A dependent grounding walk threads a semantic invariant through the actual State
edges. The current row obtains its step and frame from the incoming invariant and gives
the next row the invariant only after physical Memory has grounded its complete footprint. -/
theorem walk_ordered (program : GuestProgram) (traj : Trajectory) (initial : SailState) (tl : Timeline)
    (fin : StateMsg (ZMod p))
    (finM : MemLoc → Option (MemoryMsg (ZMod p))) (invariant : StateMsg (ZMod p) → Prop) :
    ∀ (rows : List (RowFacts p)) (head : StateMsg (ZMod p))
      (live : MemLoc → Option (MemoryMsg (ZMod p))),
      (∀ r ∈ rows, invariant r.statePull →
        LocalStepFact program traj initial tl r ∧ FrameFact program traj initial tl r ∧
          (Grounded program traj initial tl r → invariant r.statePush)) →
      (∀ r ∈ rows, RowOKCore r) →
      (∀ r ∈ rows, ∀ n : ℕ, StateMsg.timeNat r.statePull = tl.start n →
        StateMsg.timeNat r.statePush = tl.start (n + 1)) →
      invariant head → LocalStateTruth program traj tl head →
      LiveOK traj initial tl (StateMsg.timeNat head) live →
      Multiset.Walk.IsWalk (fun r => (r.statePull, r.statePush)) head fin rows →
      (∀ loc : MemLoc, optMS (live loc) + pushesAt rows loc
        = optMS (finM loc) + pullsAt rows loc) →
      invariant fin ∧ (∀ r ∈ rows, Grounded program traj initial tl r) ∧
        LocalStateTruth program traj tl fin ∧
        ∀ (loc : MemLoc) (m : MemoryMsg (ZMod p)), finM loc = some m →
          MemoryMsg.locOf m = loc ∧
          LocalMemTruth traj initial tl m ∧
          LocalValueAt traj initial tl loc (StateMsg.timeNat fin) m.value ∧
          MemoryMsg.timeNat m ≤ StateMsg.timeNat fin := by
  intro rows
  induction rows with
  | nil =>
    intro head live _ _ _ prior h_head h_live path h_mbal
    have h_fin : head = fin := path
    subst h_fin
    refine ⟨prior, by simp, h_head, fun loc m hm => ?_⟩
    have h_fm : optMS (live loc) = optMS (finM loc) := by
      simpa [pullsAt, pushesAt] using h_mbal loc
    rw [hm, optMS_some] at h_fm
    cases hlv : live loc with
    | none => rw [hlv, optMS_none] at h_fm; simp at h_fm
    | some m' =>
      rw [hlv, optMS_some, Multiset.singleton_inj] at h_fm
      subst h_fm
      exact h_live loc m' hlv
  | cons r rows ih =>
    intro head live advance h_ok h_tl prior h_head h_live path h_mbal
    have hr_mem : r ∈ r :: rows := List.mem_cons_self
    have h_rok := h_ok r hr_mem
    obtain ⟨hr_pull, tail⟩ := path
    change r.statePull = head at hr_pull
    have h_rtruth : LocalStateTruth program traj tl r.statePull := by
      rw [hr_pull]; exact h_head
    have ht_head : StateMsg.timeNat r.statePull = StateMsg.timeNat head := by rw [hr_pull]
    -- the popped row's position on the timeline, and its committed window endpoints
    have hex := h_rtruth
    obtain ⟨nh, -, -, hpull_start, -, -, -⟩ := hex
    have hpush_start : StateMsg.timeNat r.statePush = tl.start (nh + 1) :=
      h_tl r hr_mem nh hpull_start
    have hgap8 := tl.gap nh
    have hsub : ∀ r' ∈ rows, r' ∈ r :: rows := fun _ h => List.mem_cons_of_mem _ h
    have ok_rest : ∀ r' ∈ rows, RowOKCore r' := fun r' h => h_ok r' (hsub r' h)
    have h_opush : ∀ loc : MemLoc, ∀ m ∈ pushesAt rows loc,
        StateMsg.timeNat r.statePull + 8 ≤ MemoryMsg.timeNat m :=
      fun loc m hm => le_trans h_rok.timeGap (push_ge_start tail ok_rest loc m hm)
    -- the pulled-record `ClkBound`s for `r`'s per-key touches, from the memory balance alone (1f):
    -- every pull record is the frontier or some row's own push, both `ClkBound`.  This is the
    -- currency-free input `chainOK` needs to rebuild each chain's `slot` (`prev_clk < access_clk`).
    have h_pullClk : ∀ (loc : MemLoc), ∀ pq ∈ rowTouchesAt r loc,
        SP1Clean.Channels.MemoryMsg.ClkBound (pq : Touch p).1.1 := fun loc pq hpq =>
      pull_clkBound_of_balance h_ok h_live h_mbal hr_mem
        (List.of_mem_zip (mem_rowTouchesAt.mp hpq).1).1
    have hcok : ∀ loc : MemLoc, ChainOK loc (StateMsg.timeNat r.statePull) (rowTouchesAt r loc) :=
      fun loc => h_rok.chainOK loc (h_pullClk loc)
    -- (B) the per-key chain forcing at every key `r` touches: the frontier holds the chain's head
    -- pull, the intra-row links are derived from balance, the whole chain cancels, and the chain's
    -- last push is the new frontier with the re-established time bound.
    have h_key : ∀ (loc : MemLoc) (hne' : rowTouchesAt r loc ≠ []),
        live loc = some ((rowTouchesAt r loc).head hne').1.1 ∧
          List.IsChain (fun a b : Touch p => b.1.1 = a.2) (rowTouchesAt r loc) ∧
          (((rowTouchesAt r loc).getLast hne').2 ::ₘ pushesAt rows loc
            = optMS (finM loc) + pullsAt rows loc) ∧
          MemoryMsg.timeNat ((rowTouchesAt r loc).getLast hne').2
            ≤ StateMsg.timeNat r.statePull + 4 := by
      intro loc hne'
      have hbal := h_mbal loc
      rw [pushesAt_cons, pullsAt_cons, rowPushesAt_eq h_rok.touches loc,
        rowPullsAt_eq h_rok.touches loc,
        add_left_comm (optMS (finM loc))
          (↑(chainPulls (rowTouchesAt r loc)) : Multiset (MemoryMsg (ZMod p)))] at hbal
      exact chainForcing_step_of_gap hne' (hcok loc) (h_opush loc) hbal
    -- each pull's source: the per-key chain forces it to carry the frontier record's value, and to
    -- be either that record itself (a chain-head pull) or one of the row's own pushes (a same-key
    -- re-read), read inside the location's pre-effect window
    have h_src : ∀ mp ∈ r.memPulls,
        (∃ m0, live (MemoryMsg.locOf mp.1) = some m0 ∧ mp.1.value = m0.value ∧
          (mp.1 = m0 ∨ mp.1 ∈ r.memPushes)) ∧
        StateMsg.timeNat r.statePull ≤ mp.2 ∧
        mp.2 ≤ StateMsg.timeNat r.statePull + readWindow (MemoryMsg.locOf mp.1) := by
      intro mp hmp
      obtain ⟨q, hq_zip⟩ := mem_zip_of_mem_left h_rok.touches mp hmp
      have hto : TouchOK (StateMsg.timeNat r.statePull) mp q :=
        List.forall₂_zip h_rok.touches hq_zip
      have hmem_own : (mp, q) ∈ rowTouchesAt r (MemoryMsg.locOf mp.1) :=
        mem_rowTouchesAt.mpr ⟨hq_zip, hto.loc_eq⟩
      have hne' : rowTouchesAt r (MemoryMsg.locOf mp.1) ≠ [] := List.ne_nil_of_mem hmem_own
      obtain ⟨hlive_eq, hlink, -, -⟩ := h_key _ hne'
      refine ⟨⟨_, hlive_eq, chain_pull_values _ (hcok _) hlink hne' (mp, q) hmem_own, ?_⟩,
        (hcok _).read_lo (mp, q) hmem_own, (hcok _).read_hi (mp, q) hmem_own⟩
      rcases chain_pull_head_or_push _ hne' hlink (mp, q) hmem_own with hhd | hpush
      · exact Or.inl hhd
      · refine Or.inr ?_
        obtain ⟨pq', hpq', hpq'_eq⟩ := mem_chainPushes.mp hpush
        rw [← hpq'_eq]
        exact (List.of_mem_zip (mem_rowTouchesAt.mp hpq').1).2
    -- read-time currency for `r`'s pulls: every chain pull carries the frontier value (nothing
    -- can follow a same-key write), current throughout the location's pre-effect read window
    have h_curr : ∀ mp ∈ r.memPulls, SP1Clean.Channels.MemoryMsg.isU64 mp.1 ∧
        SP1Clean.Channels.MemoryMsg.ClkBound mp.1 ∧
        LocalValueAt traj initial tl (MemoryMsg.locOf mp.1) mp.2 mp.1.value := by
      intro mp hmp
      obtain ⟨⟨m0, hlive_eq, hveq, hsrc⟩, hlo, hhi⟩ := h_src mp hmp
      obtain ⟨-, hmt₀, hval₀, -⟩ := h_live _ _ hlive_eq
      refine ⟨by simpa [SP1Clean.Channels.MemoryMsg.isU64, hveq] using hmt₀.1, ?_, ?_⟩
      · -- `ClkBound`: a head pull is the frontier record (bound from `LiveOK`'s
        -- `LocalMemTruth`); a same-key re-read pull is one of the row's own pushes (bound from
        -- `RowOKCore.pushClkBound` — the currency-circularity break).
        rcases hsrc with rfl | hpush
        · exact hmt₀.2.1
        · exact h_rok.pushClkBound mp.1 hpush
      · rw [← hveq, ← ht_head] at hval₀
        refine localValueAt_shift_window _ (n := nh) (le_of_eq hpull_start.symm) ?_ ?_ ?_ hval₀
        · rw [← hpull_start]; exact Nat.le_add_right _ _
        · rw [← hpull_start]; exact hlo
        · rw [← hpull_start]; exact hhi
    -- (C) fire the row's StepFact
    obtain ⟨step, frame, preserve⟩ := advance r hr_mem (hr_pull ▸ prior)
    have h_after := step h_rtruth h_curr
    -- the row is Grounded: head pulls are true frontier records, tail pulls are the row's own
    -- (just-fired) read-back pushes
    have h_ground_r : Grounded program traj initial tl r := by
      refine ⟨h_rtruth, fun mp hmp => ⟨?_, (h_curr mp hmp).2.2⟩⟩
      obtain ⟨⟨m0, hlive_eq, -, hsrc⟩, -, -⟩ := h_src mp hmp
      rcases hsrc with rfl | hpush
      · exact (h_live _ _ hlive_eq).2.1
      · exact h_after.2 mp.1 hpush
    -- the new frontier: the chain's last push where the row touched, unchanged elsewhere
    have h_liveOK' : LiveOK traj initial tl (StateMsg.timeNat r.statePush)
        (fun loc => ((rowTouchesAt r loc).getLast?.map (·.2)).or (live loc)) := by
      intro loc m hm
      dsimp only at hm
      by_cases hemp : rowTouchesAt r loc = []
      · -- untouched key: the frontier record persists via the row's frame
        rw [hemp] at hm
        simp only [List.getLast?_nil, Option.map_none, Option.none_or] at hm
        obtain ⟨hloc_m, hmt_m, hval_m, htime_m⟩ := h_live loc m hm
        refine ⟨hloc_m, hmt_m, ?_, by omega⟩
        refine frame h_rtruth h_curr loc m.value ?_ ?_
        · intro m' hm' hml
          exfalso
          have hmem' : m' ∈ rowPushesAt r loc := List.mem_filter.mpr ⟨hm', by simpa using hml⟩
          rw [rowPushesAt_eq h_rok.touches loc, hemp] at hmem'
          simp [chainPushes] at hmem'
        · rw [ht_head]; exact hval_m
      · -- touched key: the chain's last push is the new frontier record
        obtain ⟨hlive_eq, hlink, -, hlast⟩ := h_key loc hemp
        rw [List.getLast?_eq_some_getLast hemp] at hm
        simp only [Option.map_some, Option.some_or, Option.some.injEq] at hm
        subst hm
        have hlast_mem : (rowTouchesAt r loc).getLast hemp ∈ rowTouchesAt r loc :=
          List.getLast_mem hemp
        have hloc_q : MemoryMsg.locOf ((rowTouchesAt r loc).getLast hemp).2 = loc :=
          (hcok loc).push_loc _ hlast_mem
        have hq_mem : ((rowTouchesAt r loc).getLast hemp).2 ∈ r.memPushes :=
          (List.of_mem_zip (mem_rowTouchesAt.mp hlast_mem).1).2
        have hmt_q := h_after.2 _ hq_mem
        refine ⟨hloc_q, hmt_q, ?_, by omega⟩
        rcases (hcok loc).push_kind _ hlast_mem with ⟨hv, -⟩ | hw
        · -- read-back last slot: the whole chain is read-backs of the (still-current) frontier
          -- value — frame across
          obtain ⟨-, -, hval₀, -⟩ := h_live loc _ hlive_eq
          have hpushv := chain_push_values _ (hcok loc) hlink hemp hv
          refine frame h_rtruth h_curr loc
            ((rowTouchesAt r loc).getLast hemp).2.value ?_ ?_
          · intro m' hm' hml
            have hmem' : m' ∈ rowPushesAt r loc := List.mem_filter.mpr ⟨hm', by simpa using hml⟩
            rw [rowPushesAt_eq h_rok.touches loc] at hmem'
            obtain ⟨pq', hpq', hpq'_eq⟩ := mem_chainPushes.mp hmem'
            rw [← hpq'_eq, hpushv pq' hpq', hpushv _ hlast_mem]
          · rw [hpushv _ hlast_mem, ht_head]; exact hval₀
        · -- write last slot: the push's own MemTruth at `t + writeOffset`, shifted to the
          -- timeline's next step start
          have hmt := hmt_q.2.2; rw [hloc_q] at hmt
          cases loc with
          | reg i =>
            rw [writeOffset_reg] at hw
            exact localValueAt_shift_reg (n := nh)
              (Or.inr ⟨by omega, by omega, by omega, by omega⟩) hmt
          | ram a =>
            rw [writeOffset_ram] at hw
            exact localValueAt_shift_ram (n := nh)
              (Or.inr ⟨by omega, by omega, by omega, by omega⟩) hmt
    -- per-key memory balance advances: cancel the consumed frontier chain
    have h_mbal' : ∀ loc : MemLoc,
        optMS (((rowTouchesAt r loc).getLast?.map (·.2)).or (live loc)) + pushesAt rows loc
          = optMS (finM loc) + pullsAt rows loc := by
      intro loc
      by_cases hemp : rowTouchesAt r loc = []
      · have hbal := h_mbal loc
        rw [pushesAt_cons, pullsAt_cons, rowPushesAt_eq h_rok.touches loc,
          rowPullsAt_eq h_rok.touches loc, hemp] at hbal
        simp only [chainPushes, chainPulls, List.map_nil, Multiset.coe_nil, zero_add] at hbal
        rw [hemp]; simpa using hbal
      · obtain ⟨-, -, hcancel, -⟩ := h_key loc hemp
        rw [List.getLast?_eq_some_getLast hemp]
        simp only [Option.map_some, Option.some_or, optMS_some, Multiset.singleton_add]
        exact hcancel
    -- recurse on the rest
    obtain ⟨atEnd, hg_rest, hfin, hfinM⟩ := ih r.statePush
      (fun loc => ((rowTouchesAt r loc).getLast?.map (·.2)).or (live loc))
      (fun r' h => advance r' (hsub r' h))
      ok_rest (fun r' h => h_tl r' (hsub r' h))
      (preserve h_ground_r) h_after.1 h_liveOK' tail h_mbal'
    exact ⟨atEnd, List.forall_mem_cons.mpr ⟨h_ground_r, hg_rest⟩, hfin, hfinM⟩

omit [Fact (2 ^ 17 < p)] in
/-- For an unordered collection of rows, derive a complete execution order
from State balance. The Memory ledgers are unchanged by this permutation. -/
theorem walk_with_invariant (program : GuestProgram) (traj : Trajectory) (initial : SailState) (tl : Timeline)
    (fin : StateMsg (ZMod p))
    (finM : MemLoc → Option (MemoryMsg (ZMod p))) (invariant : StateMsg (ZMod p) → Prop) :
    ∀ (rows : List (RowFacts p)) (head : StateMsg (ZMod p))
      (live : MemLoc → Option (MemoryMsg (ZMod p))),
      (∀ r ∈ rows, invariant r.statePull →
        LocalStepFact program traj initial tl r ∧ FrameFact program traj initial tl r ∧
          (Grounded program traj initial tl r → invariant r.statePush)) →
      (∀ r ∈ rows, RowOKCore r) →
      (∀ r ∈ rows, ∀ n : ℕ, StateMsg.timeNat r.statePull = tl.start n →
        StateMsg.timeNat r.statePush = tl.start (n + 1)) →
      invariant head → LocalStateTruth program traj tl head →
      LiveOK traj initial tl (StateMsg.timeNat head) live →
      (head ::ₘ (↑(rows.map (·.statePush)) : Multiset (StateMsg (ZMod p)))
        = fin ::ₘ ↑(rows.map (·.statePull))) →
      (∀ loc : MemLoc, optMS (live loc) + pushesAt rows loc
        = optMS (finM loc) + pullsAt rows loc) →
      invariant fin ∧ (∀ r ∈ rows, Grounded program traj initial tl r) ∧
        LocalStateTruth program traj tl fin ∧
        ∀ (loc : MemLoc) (m : MemoryMsg (ZMod p)), finM loc = some m →
          MemoryMsg.locOf m = loc ∧
          LocalMemTruth traj initial tl m ∧
          LocalValueAt traj initial tl loc (StateMsg.timeNat fin) m.value ∧
          MemoryMsg.timeNat m ≤ StateMsg.timeNat fin := by
  intro rows head live advance ok timing prior genesis memory stateBalance memoryBalance
  let edge := fun r : RowFacts p => (r.statePull, r.statePush)
  have balance : Multiset.RankedGrounding.EndpointBalanced (↑rows) edge head fin := by
    simpa only [Multiset.RankedGrounding.EndpointBalanced, Multiset.map_coe, edge] using stateBalance
  obtain ⟨path, ordered, covers⟩ := Multiset.RankedGrounding.exists_exhaustiveTrail_of_endpointBalanced
    (↑rows) edge StateMsg.timeNat head fin balance (by
      intro r member
      change StateMsg.timeNat r.statePull < StateMsg.timeNat r.statePush
      have gap := (ok r (Multiset.mem_coe.mp member)).timeGap
      omega)
  have perm := Multiset.coe_eq_coe.mp covers
  obtain ⟨finished, grounded, result⟩ := walk_ordered program traj initial tl fin finM invariant
    path head live (fun r h => advance r (perm.mem_iff.mp h)) (fun r h => ok r (perm.mem_iff.mp h))
    (fun r h => timing r (perm.mem_iff.mp h)) prior genesis memory ordered (by
      intro loc
      rw [pushesAt_perm perm, pullsAt_perm perm]
      exact memoryBalance loc)
  exact ⟨finished, fun r h => grounded r (perm.mem_iff.mpr h), result⟩

end SP1Clean.Soundness.TimedGrounding

namespace SP1Clean.Soundness

open SP1Clean.Semantics

variable {p : ℕ}

/-! ## Telescoping a State walk

Pure `Multiset.Walk.IsWalk` arithmetic over an arbitrary row type — no grounding content, no instruction
class, no fixed divisor. -/

/-- A State-message walk with a row-dependent positive-width schedule has the expected endpoint
clock count.  No instruction class, fixed divisor, or concrete edge map is baked into this
telescoping theorem; the capstone instantiates it at the canonicalized decoded edge. -/
theorem clockCount_of_stateWalk_durations {α : Type*}
    (edge : α → Channels.StateMsg (ZMod p) × Channels.StateMsg (ZMod p))
    (duration : α → ℕ) :
    ∀ {initial final : Channels.StateMsg (ZMod p)}
      {rows : List α},
      Multiset.Walk.IsWalk edge initial final rows →
      (∀ decoded ∈ rows,
        Semantics.StateMsg.timeNat (edge decoded).2 =
          Semantics.StateMsg.timeNat (edge decoded).1 + duration decoded) →
      Semantics.StateMsg.timeNat initial + (rows.map duration).sum =
        Semantics.StateMsg.timeNat final := by
  intro initial final rows walk steps
  induction rows generalizing initial with
  | nil =>
      change initial = final at walk
      subst final
      simp
  | cons decoded rows ih =>
      obtain ⟨source, tail⟩ := walk
      have sourceTime := congrArg Semantics.StateMsg.timeNat source
      have rowStep := steps decoded List.mem_cons_self
      have tailCount := ih tail (fun other otherMem =>
        steps other (List.mem_cons_of_mem decoded otherMem))
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Locate a row in a State walk by the sum of all preceding row-dependent durations. -/
theorem statePullTime_of_stateWalk_durations {α : Type*}
    (edge : α → Channels.StateMsg (ZMod p) × Channels.StateMsg (ZMod p))
    (duration : α → ℕ) :
    ∀ {initial final : Channels.StateMsg (ZMod p)}
      {rows : List α},
      Multiset.Walk.IsWalk edge initial final rows →
      (∀ decoded ∈ rows,
        Semantics.StateMsg.timeNat (edge decoded).2 =
          Semantics.StateMsg.timeNat (edge decoded).1 + duration decoded) →
      ∀ done decoded suffix, rows = done ++ decoded :: suffix →
        Semantics.StateMsg.timeNat (edge decoded).1 =
          Semantics.StateMsg.timeNat initial + (done.map duration).sum := by
  intro initial final rows walk steps done
  induction done generalizing initial rows with
  | nil =>
      intro decoded suffix rowsEq
      subst rows
      obtain ⟨source, -⟩ := walk
      simpa using congrArg Semantics.StateMsg.timeNat source
  | cons head done ih =>
      intro decoded suffix rowsEq
      subst rows
      obtain ⟨source, tail⟩ := walk
      have headStep := steps head List.mem_cons_self
      have tailSteps : ∀ row ∈ done ++ decoded :: suffix,
          Semantics.StateMsg.timeNat (edge row).2 =
            Semantics.StateMsg.timeNat (edge row).1 + duration row := by
        intro row rowMem
        exact steps row (List.mem_cons_of_mem head rowMem)
      have position := ih tail tailSteps decoded suffix rfl
      have sourceTime := congrArg Semantics.StateMsg.timeNat source
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Every row of a duration-generic State walk begins in the same residue class modulo eight as the
public initial State record, provided each row's own window is a multiple of eight.

A 264-tick syscall preserves the same residue as an ordinary eight-tick instruction.
Grounding uses only the lower bound on duration. -/
theorem statePullAlign8_of_durations {α : Type*}
    (edge : α → Channels.StateMsg (ZMod p) × Channels.StateMsg (ZMod p))
    (duration : α → ℕ) :
    ∀ {initial final : Channels.StateMsg (ZMod p)}
      {rows : List α},
      Multiset.Walk.IsWalk edge initial final rows →
      (∀ row ∈ rows, 8 ∣ duration row) →
      (∀ row ∈ rows,
        Semantics.StateMsg.timeNat (edge row).2 =
          Semantics.StateMsg.timeNat (edge row).1 + duration row) →
      ∀ row ∈ rows,
        Semantics.StateMsg.timeNat (edge row).1 % 8 =
          Semantics.StateMsg.timeNat initial % 8 := by
  intro initial final rows walk dvd steps row rowMem
  obtain ⟨done, suffix, rowsEq⟩ := List.append_of_mem rowMem
  have position :=
    statePullTime_of_stateWalk_durations edge duration walk steps done row suffix rowsEq
  have prefixDvd : 8 ∣ (done.map duration).sum := by
    refine List.dvd_sum ?_
    intro x xMem
    obtain ⟨a, aMem, rfl⟩ := List.mem_map.mp xMem
    exact dvd a (by rw [rowsEq]; exact List.mem_append_left _ aMem)
  obtain ⟨c, hc⟩ := prefixDvd
  omega

end SP1Clean.Soundness
