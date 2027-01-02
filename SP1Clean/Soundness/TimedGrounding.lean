module

public import SP1Clean.Semantics.Execution.SailStep
public import SP1Clean.Soundness.TouchChains

/-! # Memory ledgers for timed grounding

Each row records a State edge and paired Memory accesses. The ledger at a location
counts the initial record and pushes against the final record and pulls, retaining
multiplicities. A missing boundary record contributes zero.

`GenericWalk` follows a verified State walk. A row advances the clock by at least
eight ticks. Its register writes land at offset four, its RAM writes at offset one.
Hence later rows cannot supply a push required in this window. At each touched
location `chainForcing_step_of_gap` identifies the first pull with the live
record and links the remaining accesses in order. The last push becomes the next
frontier record. Aliasing registers need no special case.

The walk also needs a local step and a frame for every unchanged location. Both
are relative to the selected shard's initial state and timeline. Boot reachability
is established separately when the shard is anchored in the machine model. -/

public section

namespace SP1Clean.Soundness.TimedGrounding

open Sail LeanRV64D LeanRV64D.Functions
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-! ## The register-epoch view of `microValue` -/

/-- One real Sail step determines `stepOnce`. -/
lemma stepOnce_of_sailStep {s s' : SailState} (h : SailStep s s') :
    Machine.stepOnce s = some s' := by
  obtain ⟨b, hrun⟩ := h
  unfold Machine.stepOnce
  rw [hrun]

/-! ## The per-row records

The schedule offsets (`writeOffset`/`readWindow`), `optMS`, the touch/chain structures
(`Touch`/`TouchOK`/`ChainOK`/`rowTouchesAt`/`rowPullsAt`/`rowPushesAt`), and the SP-6 balance
lemmas live in `Soundness/TouchChains.lean` (same namespace). -/

/-- **The carrier alignment relation** (Phase B1). The engine's `RowOK` pairs each pull positionally
with the same-location push at that push's micro-time (`t+3`/`t+2` for the register read-backs, `t`
for the write slot), so the walk must be fed an *aligned* carrier — but `ChipGroundingContracts`
proves `LocalStepFact`/`FrameFact` over the *ordinary* carrier (every pull read at the window start
`t`, in emitted order), and the row-`Spec` consumers read the ordinary carrier too. `AlignsWith
r_align r_ord` records that the two share their state edge and push list and that every ordinary pull
is matched by an aligned pull carrying the same message inside the pre-write register epoch
inside that location's pre-effect read window: `[t, t+4)` for registers and the singleton
`[t, t+1)` point for RAM. -/
structure AlignsWith (r_align r_ord : RowFacts p) : Prop where
  statePull : r_align.statePull = r_ord.statePull
  statePush : r_align.statePush = r_ord.statePush
  /-- The aligned push list is a *permutation* of the ordinary one (not a list equality): the aligned
  carrier reorders the pushes into per-key push-time order so `RowOK.chain_mono` holds at aliased keys
  (`add x3,x1,x1`), while the ordinary carrier keeps the emitted order. -/
  pushes : r_align.memPushes.Perm r_ord.memPushes
  /-- The aligned pull *messages* are a permutation of the ordinary ones — needed for the memory-bus
  balance's carrier-invariance (`match_` alone is one-directional and does not give it). -/
  pulls : (r_align.memPulls.map Prod.fst).Perm (r_ord.memPulls.map Prod.fst)
  ordTime : ∀ mp ∈ r_ord.memPulls, mp.2 = StateMsg.timeNat r_ord.statePull
  match_ : ∀ mp ∈ r_ord.memPulls, ∃ mp' ∈ r_align.memPulls, mp'.1 = mp.1 ∧
    StateMsg.timeNat r_align.statePull ≤ mp'.2 ∧
    mp'.2 ≤ StateMsg.timeNat r_align.statePull + readWindow (MemoryMsg.locOf mp.1)

/-! ## State-edge re-spelling (W3)

The canonicalized State trail (`Soundness/StateCanon.lean`) walks the *re-limbed* endpoints
`canonState (decodedStateEdge …)`, because only there do the StateBump rows' re-limbing edges cancel
as self-loops.  The engine, however, is fed a carrier built from the physical row's own columns.
`stateRespell` is the one-field exchange between the two: it replaces a row's State pull/push
*messages* while keeping the whole memory side, and every fact the timed walk consumes transports
across it as soon as the two spellings agree on the ℕ time and the 64-bit pc image — which
`timeNat_canonState`/`pcBits_canonState` supply on goodness-filtered rows. -/

/-- Re-spell a row's State edge, keeping the fetch and the whole memory side. -/
@[expose] def stateRespell (r : RowFacts p) (pull push : StateMsg (ZMod p)) : RowFacts p :=
  { r with statePull := pull, statePush := push }

/-! ## Per-key record lists -/

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
@[simp] theorem stateRespell_memPulls (r : RowFacts p) (pull push : StateMsg (ZMod p)) :
    (stateRespell r pull push).memPulls = r.memPulls := rfl

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
@[simp] theorem stateRespell_memPushes (r : RowFacts p) (pull push : StateMsg (ZMod p)) :
    (stateRespell r pull push).memPushes = r.memPushes := rfl

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
@[simp] theorem stateRespell_statePull (r : RowFacts p) (pull push : StateMsg (ZMod p)) :
    (stateRespell r pull push).statePull = pull := rfl

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
@[simp] theorem stateRespell_statePush (r : RowFacts p) (pull push : StateMsg (ZMod p)) :
    (stateRespell r pull push).statePush = push := rfl

/-- All pulled prior messages of a batch at location `loc` (as a multiset — order is irrelevant). -/
@[expose] def pullsAt (rows : List (RowFacts p)) (loc : MemLoc) : Multiset (MemoryMsg (ZMod p)) :=
  (rows.map fun r => (↑(rowPullsAt r loc) : Multiset (MemoryMsg (ZMod p)))).sum

/-- All pushed messages of a batch at location `loc`. -/
@[expose] def pushesAt (rows : List (RowFacts p)) (loc : MemLoc) : Multiset (MemoryMsg (ZMod p)) :=
  (rows.map fun r => (↑(rowPushesAt r loc) : Multiset (MemoryMsg (ZMod p)))).sum

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- A batch's pushes split along a concatenation. This is what lets the walked carrier's Memory
balance be read off the instruction and syscall tables separately, once `pushesAt_perm` has put the
interleaving into two blocks. -/
@[simp] theorem pushesAt_append (l l' : List (RowFacts p)) (loc : MemLoc) :
    pushesAt (l ++ l') loc = pushesAt l loc + pushesAt l' loc := by
  rw [pushesAt, List.map_append, List.sum_append, ← pushesAt, ← pushesAt]

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- The pulled twin of `pushesAt_append`. -/
@[simp] theorem pullsAt_append (l l' : List (RowFacts p)) (loc : MemLoc) :
    pullsAt (l ++ l') loc = pullsAt l loc + pullsAt l' loc := by
  rw [pullsAt, List.map_append, List.sum_append, ← pullsAt, ← pullsAt]

omit [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)] in
/-- `pushesAt`/`pullsAt` are permutation-invariant in the row batch (a `List.sum` of per-row
multisets). -/
theorem pushesAt_perm {rows rows' : List (RowFacts p)} (h : rows.Perm rows') (loc : MemLoc) :
    pushesAt rows loc = pushesAt rows' loc :=
  (h.map _).sum_eq

omit [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)] in
theorem pullsAt_perm {rows rows' : List (RowFacts p)} (h : rows.Perm rows') (loc : MemLoc) :
    pullsAt rows loc = pullsAt rows' loc :=
  (h.map _).sum_eq

/-! ## List/multiset helpers -/

private lemma forall₂_exists_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ b ∈ l₂, ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hR _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hR⟩
    · obtain ⟨a, ha, hab⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

lemma mem_listSum_map {α β : Type} (f : α → Multiset β) :
    ∀ (l : List α) (b : β), b ∈ (l.map f).sum ↔ ∃ a ∈ l, b ∈ f a
  | [], b => by simp
  | a :: l, b => by
    simp only [List.map_cons, List.sum_cons, Multiset.mem_add, mem_listSum_map f l b,
      List.mem_cons]
    constructor
    · rintro (h | ⟨a', ha', hb⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨a', Or.inr ha', hb⟩
    · rintro ⟨a', rfl | ha', hb⟩
      · exact Or.inl hb
      · exact Or.inr ⟨a', ha', hb⟩

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
lemma pushesAt_cons (r : RowFacts p) (rows : List (RowFacts p)) (loc : MemLoc) :
    pushesAt (r :: rows) loc = (↑(rowPushesAt r loc) : Multiset (MemoryMsg (ZMod p))) +
      pushesAt rows loc := by
  simp only [pushesAt, List.map_cons, List.sum_cons]

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
lemma pullsAt_cons (r : RowFacts p) (rows : List (RowFacts p)) (loc : MemLoc) :
    pullsAt (r :: rows) loc = (↑(rowPullsAt r loc) : Multiset (MemoryMsg (ZMod p))) +
      pullsAt rows loc := by
  simp only [pullsAt, List.map_cons, List.sum_cons]

/-! ## Engine carriers over a timeline

The walk's row carriers and epoch-shift lemmas over a `Timeline`; the truth predicates they consume
live in `Semantics/Transition/GenericTruth`. -/

/-- A row can take any duration of at least eight ticks. The verified walk
orders its successors, so no separate global clock residue is needed here. -/
structure RowOKCore (r : RowFacts p) : Prop where
  timeGap : StateMsg.timeNat r.statePull + 8 ≤ StateMsg.timeNat r.statePush
  touches : List.Forall₂ (TouchOK (StateMsg.timeNat r.statePull)) r.memPulls r.memPushes
  chain_mono : ∀ loc : MemLoc, List.IsChain
    (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2) (rowTouchesAt r loc)
  pushClkBound : ∀ m ∈ r.memPushes, SP1Clean.Channels.MemoryMsg.ClkBound m
  slotOfClkBound : ∀ pq ∈ r.memPulls.zip r.memPushes,
    SP1Clean.Channels.MemoryMsg.ClkBound (pq : Touch p).1.1 →
    MemoryMsg.timeNat (pq : Touch p).1.1 < MemoryMsg.timeNat pq.2

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- Only the two State times enter the local row conditions. -/
theorem rowOKCore_stateRespell {r : RowFacts p} {pull push : StateMsg (ZMod p)}
    (hpull : StateMsg.timeNat pull = StateMsg.timeNat r.statePull)
    (hpush : StateMsg.timeNat push = StateMsg.timeNat r.statePush)
    (h : RowOKCore r) :
    RowOKCore (stateRespell r pull push) where
  timeGap := by
    show StateMsg.timeNat pull + 8 ≤ StateMsg.timeNat push
    rw [hpull, hpush]
    exact h.timeGap
  touches := by
    show List.Forall₂ (TouchOK (StateMsg.timeNat pull)) r.memPulls r.memPushes
    rw [hpull]
    exact h.touches
  chain_mono := h.chain_mono
  pushClkBound := h.pushClkBound
  slotOfClkBound := h.slotOfClkBound

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- The ledger supplies the bounds on pulled clocks needed to order each slot. -/
lemma RowOKCore.chainOK {r : RowFacts p} (hok : RowOKCore r)
    (loc : MemLoc)
    (hclk : ∀ pq ∈ rowTouchesAt r loc,
      SP1Clean.Channels.MemoryMsg.ClkBound (pq : Touch p).1.1) :
    ChainOK loc (StateMsg.timeNat r.statePull) (rowTouchesAt r loc) := by
  have hmem : ∀ pq ∈ rowTouchesAt r loc,
      TouchOK (StateMsg.timeNat r.statePull) pq.1 pq.2 ∧ MemoryMsg.locOf pq.2 = loc := by
    intro pq hpq
    obtain ⟨hz, hloc⟩ := mem_rowTouchesAt.mp hpq
    exact ⟨List.forall₂_zip hok.touches hz, hloc⟩
  refine
    { pull_loc := fun pq hpq => ?_
      push_loc := fun pq hpq => (hmem pq hpq).2
      slot := fun pq hpq =>
        hok.slotOfClkBound pq (mem_rowTouchesAt.mp hpq).1 (hclk pq hpq)
      read_lo := fun pq hpq => (hmem pq hpq).1.read_lo
      read_hi := fun pq hpq => ?_
      push_kind := fun pq hpq => ?_
      push_mono := hok.chain_mono loc }
  · rw [← (hmem pq hpq).1.loc_eq]; exact (hmem pq hpq).2
  · have h := (hmem pq hpq).1.read_hi
    rwa [(hmem pq hpq).1.loc_eq.symm.trans (hmem pq hpq).2] at h
  · rcases (hmem pq hpq).1.push_kind with h | h
    exacts [Or.inl h, Or.inr (by rwa [(hmem pq hpq).2] at h)]

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- A push occurs no earlier than its row. -/
lemma pushTimeGe_core {r : RowFacts p} (hok : RowOKCore r)
    {q : MemoryMsg (ZMod p)} (hq : q ∈ r.memPushes) :
    StateMsg.timeNat r.statePull ≤ MemoryMsg.timeNat q := by
  obtain ⟨mp, -, hto⟩ := forall₂_exists_left hok.touches q hq
  exact hto.push_lo

end SP1Clean.Soundness.TimedGrounding
