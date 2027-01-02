module

public import SP1Clean.Machine.Ledger.InteractionBus
public import SP1Clean.Machine.Ledger.InteractionProjection
public import ToClean.Air.Tally
public import Mathlib.Data.ZMod.Basic

/-! # The field ⇒ ℤ balance bridge

Clean's `LogUpBalanced` sums `Interaction.signedMult` per message in `ZMod p`. The native
ledger sums the centered representatives of these signed weights per `LookupKey` in `ℤ`.
For a single channel, `intCast_multiplicitySum_message` identifies the cast of each integer
sum with Clean's `balanceOf`. Hence exact integer balance implies field balance.

The converse needs bounds. With fewer than `p` interactions and signed weights in
`{-1, 0, 1}`, each sum has magnitude below `p`. A sum that vanishes modulo `p` must
therefore vanish in `ℤ` (`isConsistentBalanced_of_logUpBalanced`). -/

@[expose] public section

open Clean

namespace SP1Clean.LookupAccessList

section Directed

open Air.Flat.WitnessGeneration

variable {Row : Type}

/-- Project weighted rows onto SP1 keys, recording direction as the sign of each weight. -/
def ofDirectedRows (rows : List Row) (lookup : Row → LookupKey)
    (direction : Row → Channel.Direction) (weight : Row → ℕ) : LookupAccessList :=
  rows.map fun r => accessAt (lookup r) (match direction r with
    | .push => (weight r : ℤ)
    | .pull => -(weight r : ℤ))

/-- The signed projection counts pushes minus pulls, with unrestricted natural weights. -/
theorem multiplicitySum_ofDirectedRows (rows : List Row) (lookup : Row → LookupKey)
    (direction : Row → Channel.Direction) (weight : Row → ℕ) (key : LookupKey) :
    multiplicitySum (ofDirectedRows rows lookup direction weight) key =
      (Tally.directionCount rows lookup direction weight key .push : ℤ) -
        (Tally.directionCount rows lookup direction weight key .pull : ℤ) := by
  rw [← Tally.signed_sum_eq_directionCounts]
  unfold ofDirectedRows
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    rw [List.map_cons, multiplicitySum_cons, keyOf_accessAt, multOf_accessAt, ih,
      List.map_cons, List.sum_cons]
    rfl

/-- Directional balance and signed balance agree before any reduction into a field. -/
theorem isConsistentBalanced_ofDirectedRows_iff (rows : List Row) (lookup : Row → LookupKey)
    (direction : Row → Channel.Direction) (weight : Row → ℕ) :
    isConsistentBalanced (ofDirectedRows rows lookup direction weight) ↔ ∀ key,
      Tally.directionCount rows lookup direction weight key .push =
        Tally.directionCount rows lookup direction weight key .pull := by
  simp only [isConsistentBalanced, multiplicitySum_ofDirectedRows, sub_eq_zero, Int.natCast_inj]

end Directed

/-- A list of integers each in `{-1, 0, 1}` has `|sum| ≤ length`. -/
lemma abs_sum_le_length_of_binary (l : List ℤ) (h : ∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1) :
    |l.sum| ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t IH =>
    have ha : |a| ≤ 1 := by rcases h a (by simp) with h' | h' | h' <;> simp [h']
    have hIH := IH (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hab : |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- **Field balance ⇒ ℤ balance, for a binary bus.** If every multiplicity is in `{-1, 0, 1}`, there are
fewer than `p` accesses, and every key's signed ℤ-sum is `≡ 0 (mod p)` (the native form of Clean's
field `LogUpBalanced`), then the bus is natively balanced (`isConsistentBalanced`, ℤ-sum `= 0`).
The bound `|∑| ≤ count < p` upgrades "`≡ 0 mod p`" to "`= 0`". -/
theorem isConsistentBalanced_of_intCast_zero {p : ℕ}
    (accesses : LookupAccessList)
    (hlen : accesses.length < p)
    (hbin : ∀ a ∈ accesses, multOf a = -1 ∨ multOf a = 0 ∨ multOf a = 1)
    (hmod : ∀ k, ((multiplicitySum accesses k : ℤ) : ZMod p) = 0) :
    isConsistentBalanced accesses := by
  intro k
  have hdvd : (p : ℤ) ∣ multiplicitySum accesses k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hmod k)
  have hbound : |multiplicitySum accesses k| ≤ ((filterKey accesses k).map multOf).length := by
    refine abs_sum_le_length_of_binary _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hbin a (List.mem_of_mem_filter ha)
  have hlen2 : ((filterKey accesses k).map multOf).length ≤ accesses.length := by
    rw [List.length_map, filterKey]; exact List.length_filter_le _ _
  have habs : |multiplicitySum accesses k| < (p : ℤ) := by omega
  exact Int.eq_zero_of_abs_lt_dvd hdvd habs

/-! ## From Clean interactions to native accesses

Clean's `LogUpBalanced` groups evaluated interactions by message. The native
`isConsistentBalanced` groups accesses by `LookupKey`, which also records the kind and table.
On one channel those two fields are fixed. Both `ZMod.val` and `Array.toList` are injective,
so `toAccess` preserves and reflects equality of messages. For each key in the ledger the
integer multiplicity sum casts to the corresponding Clean `balanceOf`. Absent keys have sum zero. -/

section CleanTranslation

variable {p : ℕ} [Fact p.Prime]

-- Use Clean’s field equality for the active-message filters.
attribute [local instance 2000] FiniteField.instDecidableEq

/-- The integer ledger of one raw channel recovers its field-valued balance for any queried
message, including messages absent from the ledger. -/
theorem intCast_multiplicitySum_message (interactions : List (Interaction (ZMod p)))
    (channel : RawChannel (ZMod p)) (onChannel : ∀ i ∈ interactions, i.channel = channel)
    (msg : Array (ZMod p)) :
    ((multiplicitySum (interactions.map Interaction.toAccess)
      (kindOf channel.name,channel.name,msg.toList.map ZMod.val) : ℤ) : ZMod p) = balanceOf interactions msg := by
  induction interactions with
  | nil => simp [multiplicitySum_nil,balanceOf]
  | cons i tail ih =>
    have same : keyOf (Interaction.toAccess i) = (kindOf channel.name,channel.name,msg.toList.map ZMod.val) ↔ i.msg = msg := by
      simp only [keyOf,Interaction.toAccess,onChannel i List.mem_cons_self,Prod.mk.injEq,true_and]
      exact (List.map_injective_iff.mpr (ZMod.val_injective p)).eq_iff.trans Array.toList_inj
    rw [List.map_cons,multiplicitySum_cons,Int.cast_add,balanceOf_cons,ih (fun j h => onChannel j (List.mem_cons_of_mem _ h))]
    by_cases eq : i.msg = msg
    · simp only [same,eq,ite_true,add_left_inj]
      exact intCast_signedVal i.signedMult
    · simp only [same,eq,ite_false,Int.cast_zero]

/-- At the key of an observed interaction the integer ledger recovers precisely its
message balance. -/
theorem intCast_multiplicitySum_map_toAccess_eq_balanceOf
    (interactions : List (Interaction (ZMod p))) (channel : RawChannel (ZMod p))
    (h_channel : ∀ i ∈ interactions, i.channel = channel)
    (i₀ : Interaction (ZMod p)) (hi₀ : i₀ ∈ interactions) :
    ((multiplicitySum (interactions.map Interaction.toAccess)
      (keyOf (Interaction.toAccess i₀)) : ℤ) : ZMod p) =
      balanceOf interactions i₀.msg := by
  simpa only [keyOf,Interaction.toAccess,h_channel i₀ hi₀] using
    intCast_multiplicitySum_message interactions channel h_channel i₀.msg

/-- **Per-key cast-sum zero.** For a single-channel interaction list whose Clean per-message balance
vanishes, the `Interaction.toAccess`-image's ℤ-multiplicity-sum at *every* `LookupKey` is `≡ 0 (mod p)`
— the `hmod` input of `isConsistentBalanced_of_intCast_zero`. Keys of same-channel interactions
separate exactly on the message (`ZMod.val` + `Array.toList` injectivity), so a touched key's sum casts
to one `balanceOf`; an untouched key sums to `0` outright. -/
theorem intCast_multiplicitySum_map_toAccess
    (interactions : List (Interaction (ZMod p))) (channel : RawChannel (ZMod p))
    (h_channel : ∀ i ∈ interactions, i.channel = channel)
    (h_zero : ∀ msg : Array (ZMod p), balanceOf interactions msg = 0)
    (k : LookupKey) :
    ((multiplicitySum (interactions.map Interaction.toAccess) k : ℤ) : ZMod p) = 0 := by
  by_cases h_ex : ∃ i ∈ interactions, keyOf (Interaction.toAccess i) = k
  · obtain ⟨i₀, hi₀, hk₀⟩ := h_ex
    rw [← hk₀]
    exact (intCast_multiplicitySum_map_toAccess_eq_balanceOf interactions channel h_channel
      i₀ hi₀).trans (h_zero i₀.msg)
  · have h0 : multiplicitySum (interactions.map Interaction.toAccess) k = 0 := by
      refine multiplicitySum_eq_zero_of_keyOf_ne fun a ha hak => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact h_ex ⟨i, hi, hak⟩
    rw [h0, Int.cast_zero]

/-- Field balance on one channel gives exact integer balance for any permutation of the
projected ledger with fewer than `p` entries and signed weights in `{-1, 0, 1}`. -/
theorem isConsistentBalanced_of_logUpBalanced
    (accesses : LookupAccessList)
    (interactions : List (Interaction (ZMod p))) (channel : RawChannel (ZMod p))
    (h_channel : ∀ i ∈ interactions, i.channel = channel)
    (h_perm : accesses.Perm (interactions.map Interaction.toAccess))
    (h_count : interactions.length < p)
    (h_bal : LogUpBalanced interactions)
    (h_bin : ∀ a ∈ accesses, multOf a = -1 ∨ multOf a = 0 ∨ multOf a = 1) :
    isConsistentBalanced accesses := by
  refine isConsistentBalanced_of_intCast_zero (p := p) accesses ?_ h_bin ?_
  · simpa only [h_perm.length_eq, List.length_map] using h_count
  · intro k
    rw [multiplicitySum_perm _ _ h_perm k]
    exact intCast_multiplicitySum_map_toAccess interactions channel h_channel h_bal k

/-- Exact integer balance casts to the actual LogUp field equation, without a count premise. -/
theorem logUpBalanced_of_isConsistentBalanced
    (accesses : LookupAccessList)
    (interactions : List (Interaction (ZMod p))) (channel : RawChannel (ZMod p))
    (h_channel : ∀ i ∈ interactions, i.channel = channel)
    (h_perm : accesses.Perm (interactions.map Interaction.toAccess))
    (h_bal : isConsistentBalanced accesses) :
    LogUpBalanced interactions := by
  intro msg
  by_cases h_ex : ∃ i ∈ interactions, i.msg = msg
  · obtain ⟨i₀, hi₀, hmsg⟩ := h_ex
    rw [← hmsg, ← intCast_multiplicitySum_map_toAccess_eq_balanceOf interactions channel
      h_channel i₀ hi₀]
    rw [← multiplicitySum_perm accesses _ h_perm _]
    simpa only [Int.cast_zero] using congrArg (fun z : ℤ => (z : ZMod p))
      (h_bal (keyOf (Interaction.toAccess i₀)))
  · have h_filter : interactions.filter (fun i => i.msg = msg) = [] := by
      exact List.filter_eq_nil_iff.mpr fun i hi himsg => h_ex ⟨i, hi, by simpa using himsg⟩
    simp only [balanceOf, h_filter, List.map_nil, List.sum_nil]


/-- Integer balance and the complete physical occurrence bound imply Clean's abstract balance. -/
theorem balancedInteractions_of_isConsistentBalanced
    (accesses : LookupAccessList)
    (interactions : List (Interaction (ZMod p))) (channel : RawChannel (ZMod p))
    (h_channel : ∀ i ∈ interactions, i.channel = channel)
    (h_perm : accesses.Perm (interactions.map Interaction.toAccess))
    (h_count : interactions.length < p)
    (h_bal : isConsistentBalanced accesses) :
    BalancedInteractions interactions := by
  apply (Balance.logUp (F := ZMod p)).balancedInteractions_of_balanced interactions
    (by simpa only [Balance.logUp, ComputableRingChar.char_eq, ZMod.ringChar_zmod_n, decide_eq_true_eq] using h_count)
  exact logUpBalanced_of_isConsistentBalanced accesses interactions channel h_channel h_perm h_bal

end CleanTranslation

end SP1Clean.LookupAccessList
