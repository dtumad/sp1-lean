module

public import SP1Clean.Export.BootHintBalance
public import SP1Clean.Export.BootHintSpans
public import ToClean.Gadgets.ChunkCuts
import ToClean.Air.MessageFilter

/-! # Identifying node lengths from the tape

One signed interaction per node and one per tape position suffice. A single
positive contribution at zero accounts for the first boundary, including
the case of an empty queue. The last contribution from a live node accounts
for the final boundary.
-/

public section

open Clean

namespace SP1Clean.Export.BootHintCuts

open Circuit Gadgets.ByteChunks BootHintBalance BootHintSpans

/-- One signed contribution per physical node and the initial boundary. -/
@[expose] def ledger (tags : List SP1Field) (ss : List (Span SP1Field)) : List (Interaction SP1Field) :=
  point 1 0 :: ((tags.zip ss).reverse.map fun (w, s) => channel.pushedIfValue w s.stop)

private theorem ledger_cons (tag : SP1Field) (tags : List SP1Field) (s : Span SP1Field) (ss : List (Span SP1Field)) :
    ledger (tag :: tags) (s :: ss) = ledger tags ss ++ [channel.pushedIfValue tag s.stop] := by
  simp [ledger]

private theorem canonical (ks : List Nat) (pad : Nat) (msg : Array SP1Field) :
    balanceOf (ledger (List.replicate ks.length 1 ++ List.replicate pad 0)
      (schedule pad ks)) msg = balanceOf ((cuts ks.reverse).map (point 1)) msg := by
  induction ks with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.nil_append, schedule]
    induction pad with
    | zero => rfl
    | succ pad ih =>
      rw [List.replicate_succ, List.replicate_succ, ledger_cons, balanceOf_append, ih]
      have weight : (channel.pushedIfValue 0 blank.stop).signedMult = 0 := rfl
      rw [balanceOf_cons, weight, ite_self]
      simp [show balanceOf ([] : List (Interaction SP1Field)) msg = 0 by rfl]
  | cons k ks ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append, schedule, ledger_cons,
      balanceOf_append, ih, List.reverse_cons, cuts, cuts, cutsFrom_snoc, List.map_append,
      balanceOf_append, List.length_reverse, List.sum_reverse, Nat.zero_add]
    rfl

private theorem total_reverse (ks : List Nat) : total ks.reverse = total ks := by
  simp [total]

/-- Tape consistency for a public width. No row count is inferred by summing
field elements. Each occupied boundary has a distinct address. -/
theorem checked_iff {n : Nat} (count pad : Nat) (ss : List (Span SP1Field)) (ns : List Nat)
    (room : total ns ≤ n) (small : n < 2^48) :
    let tags : List SP1Field := List.replicate count 1 ++ List.replicate pad 0
    Scan AddressSum.Spec tags ss ∧ LogUpBalanced (ledger tags ss ++
      marked (Vector.ofFn fun i : Fin (n+1) => if i.val ∈ cuts ns then 1 else 0)) ↔
      count = ns.length ∧ ss = schedule pad ns.reverse := by
  dsimp only
  rw [scan_iff]
  have match_lengths (ks : List Nat) (fit : total ks < 2^48) :
      LogUpBalanced (ledger (List.replicate ks.length 1 ++ List.replicate pad 0)
          (schedule pad ks) ++
        marked (Vector.ofFn fun i : Fin (n+1) => if i.val ∈ cuts ns then 1 else 0)) ↔
        ks.reverse = ns := by
    have left : ∀ i ∈ cuts ks.reverse, i < 2^48 := by
      intro i hi
      have upper : i ≤ total ks.reverse := le_of_mem_cuts hi
      rw [total_reverse] at upper
      exact upper.trans_lt fit
    have right : ∀ i ∈ cuts ns, i < n+1 :=
      fun _ hi => Nat.lt_succ_of_le ((le_of_mem_cuts hi).trans room)
    rw [← cuts_injective.eq_iff, ← marked_iff _ _ (cuts_strict _) (cuts_strict _) small left right]
    unfold LogUpBalanced
    apply forall_congr'
    intro msg
    rw [balanceOf_append, balanceOf_append, canonical]
  constructor
  · rintro ⟨⟨ks, rfl, fit, rfl⟩, h⟩
    rw [← (match_lengths ks fit).mp h, List.reverse_reverse, List.length_reverse]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have fit : total ns.reverse < 2^48 := by rw [total_reverse]; exact room.trans_lt small
    refine ⟨⟨ns.reverse, List.length_reverse, fit, rfl⟩, ?_⟩
    have ok := (match_lengths ns.reverse fit).mpr (List.reverse_reverse _)
    rwa [List.length_reverse] at ok

end SP1Clean.Export.BootHintCuts
