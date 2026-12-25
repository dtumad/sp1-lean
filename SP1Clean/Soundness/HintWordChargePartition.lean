module

public import SP1Clean.Soundness.HostHintReadPartition
import SP1ToMathlib.ListChronology

/-! # Conservation of padded HINT_READ word charges

The shared cursor gives every active transfer one active handler, including the mandatory
last transfer. Distinct handler clocks separate their physical occurrences. Each handler's
span then fixes the number of transfers from its authenticated x11 word.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.HostHintReadPartition

open Circuit Air.Flat HostHintReadCoverage

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

variable (handlers : Table (ZMod p)) (component : handlers.component = handler)
    (constraints : handlers.Constraints) (tables : List (Table (ZMod p)))
    (aligned : List.Forall₂ (fun last table => (HintReadCoverage.view last).component = table.component)
      HintReadCoverage.variants tables)
    (steps : HintReadCoverage.Steps (TransitionView.readIndexedRows HintReadCoverage.variants tables))
    (unique : ((activeEnvs handlers handlers.data).map callClock).Nodup)
    (balanced : BalancedInteractions (handlers.interactionsWith HintReadWordChip.stateChannel.toRaw ++
      tables.flatMap (·.interactionsWith HintReadWordChip.stateChannel.toRaw)))

include component constraints aligned steps unique balanced

/-- The two physical word tables contain exactly the sum of the three-limb span counts
on the active headers. Each physical cursor edge contributes once to its owning header. -/
theorem word_charge_headers :
    (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view tables).length =
      ((activeEnvs handlers handlers.data).map fun env => Address.toNat (input env).span.count).sum := by
  let words := TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view tables
  let headers := activeEnvs handlers handlers.data
  let key (row : HintReadCoverage.Row (p := p)) := clock (HintReadCoverage.rowInput row).previous
  have all := List.flatMap_filter_key_perm (headers.map callClock) words key unique
    (fun row member => List.mem_map.mpr (consumer_has_handler handlers component constraints tables aligned steps balanced row member))
  rw [← all.length_eq, List.flatMap_map, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro env member
  have grouped := balanced_for handlers component constraints tables aligned env member unique balanced
  have enabled := of_decide_eq_true (List.mem_filter.mp member).2
  rw [handler_cursor, show env activity = 1 from enabled, HintReadCoverage.cursor_interactions] at grouped
  have inventory := HintReadCoverage.complete_indices (rowsFor (callClock env) tables) (input env).first (input env).final
    (steps.select (fun row => keepWord (callClock env) row.1 row.2)) grouped (by simp [HostHintReadChip.Inputs.first, Address.toNat])
  have count := inventory.length_eq
  rw [List.length_map, List.length_range, active_rows_for] at count
  change (words.filter (fun row => decide (key row = callClock env))).length = _ at count ⊢
  exact count

/-- The two physical transfer tables carry exactly the sum of the padded lengths of their
real call headers. The argument uses the original shared ledger, including pad occurrences. -/
theorem word_charge_partition (valid : handlers.Spec) :
    (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view tables).length =
      ((activeEnvs handlers handlers.data).map fun env => Word.toNat (input env).call.arg2 / 8 + 1).sum := by
  rw [word_charge_headers handlers component constraints tables aligned steps unique balanced]
  apply congrArg List.sum
  apply List.map_congr_left
  intro env member
  have enabled := of_decide_eq_true (List.mem_filter.mp member).2
  have spec : handler.Spec env := by
    obtain ⟨row, present, same⟩ := List.mem_map.mp (List.mem_filter.mp member).1
    rw [← same, ← component]
    exact valid row present
  have live := active_spec env spec enabled
  have span : HintReadSpan.Spec (input env).span := live.2.2.2.2.2.2.2.1
  rw [span.2.2.2.2.2.2, live.2.2.2.1]

end SP1Clean.Soundness.HostHintReadPartition
