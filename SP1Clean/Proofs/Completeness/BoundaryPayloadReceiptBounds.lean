module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadGroupBounds
public import SP1Clean.Proofs.Completeness.BoundaryPayloadReceiverInputs

/-! # Unsigned capacity of actual payload receipts

Each word accounts for at most eight live bytes on either side. Each host
receipt carries one original length and its framing cost. Charging those
amounts at the paid source heights bounds both 48-bit accumulators.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

private theorem word_count_limb (w : Word SP1Field) :
    let a : fields 3 SP1Field := #v[(WordCount.count w.toBitVec64 : SP1Field),0,0]
    Address.Bounded a ∧ Address.toNat a ≤ 8 := by
  have small := WordCount.count_le w.toBitVec64
  have reduced : ((WordCount.count w.toBitVec64 : ℕ) : SP1Field).val = WordCount.count w.toBitVec64 :=
    ZMod.val_natCast_of_lt (small.trans_lt (by decide : 8 < SP1Prime))
  constructor
  · intro j
    fin_cases j <;> simp only [circuit_norm,ZMod.val_zero,reduced] <;> omega
  · simpa only [Address.toNat,circuit_norm,ZMod.val_zero,zero_mul,add_zero,reduced] using small

/-- Both measured RAM amounts fit one limb and count at most eight occupied bytes. -/
theorem Ram.measured_bounds (r : Ram SP1Field) :
    Address.Bounded r.measured.consumed ∧ Address.Bounded r.measured.produced ∧
      Address.toNat r.measured.consumed ≤ 8 ∧ Address.toNat r.measured.produced ≤ 8 :=
  ⟨(word_count_limb r.prior).1,(word_count_limb r.next).1,(word_count_limb r.prior).2,(word_count_limb r.next).2⟩

private theorem bounded_sum {α : Type} (xs : List α) (f : α → ℕ) (cap : ℕ) (each : ∀ x ∈ xs, f x ≤ cap) :
    (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := each x List.mem_cons_self
    have tail := ih (fun a h => each a (List.mem_cons_of_mem _ h))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm cap] using Nat.add_le_add head tail

private theorem totals {α β : Type} (ram : List α) (host : List β) (word : α → ℕ) (call : β → ℕ)
    (words : ram.length ≤ 2^23) (calls : host.length ≤ 2^17)
    (small : ∀ r ∈ ram, word r ≤ 8) (field : ∀ h ∈ host, call h ≤ SP1Prime+8) :
    (ram.map word).sum + (host.map call).sum < 2^48 := by
  have a := (bounded_sum ram word _ small).trans (Nat.mul_le_mul_right 8 words)
  have b := (bounded_sum host call _ field).trans (Nat.mul_le_mul_right (SP1Prime+8) calls)
  exact (Nat.add_le_add a b).trans_lt (by decide)

private theorem mapped_total {α β γ : Type} (as : List α) (bs : List β) (f : α → γ) (g : β → γ) (weight : γ → ℕ)
    (words : as.length ≤ 2^23) (calls : bs.length ≤ 2^17)
    (small : ∀ x ∈ as, weight (f x) ≤ 8) (field : ∀ y ∈ bs, weight (g y) ≤ SP1Prime+8) :
    ((as.map f ++ bs.map g).map weight).sum < 2^48 := by
  simp only [List.map_append,List.map_map,List.sum_append]
  exact totals as bs _ _ words calls small field

/-- Whole-list bounds also bound every single nonnegative within-retirement prefix. -/
theorem receiver_totals (ram : List (Ram SP1Field)) (host : List (Host SP1Field))
    (words : ram.length ≤ 2^23) (calls : host.length ≤ 2^17)
    (amount : ∀ h ∈ host, Address.toNat h.receipt.consumed + Address.toNat h.receipt.produced < SP1Prime+8) :
    let xs := ram.map Ram.measured ++ host.map Host.receipt
    xs.length < 2^48 ∧ removed xs < 2^48 ∧ added xs < 2^48 := by
  intro xs
  have size : xs.length = ram.length + host.length := by simp only [xs,List.length_append,List.length_map]
  refine ⟨size ▸ (Nat.add_le_add words calls).trans_lt (by decide : 2^23+2^17 < 2^48),?_,?_⟩
  · apply mapped_total ram host Ram.measured Host.receipt (fun c => Address.toNat c.consumed) words calls (fun r _ => r.measured_bounds.2.2.1)
    exact fun h mem => (Nat.le_add_right _ _).trans (amount h mem).le
  · apply mapped_total ram host Ram.measured Host.receipt (fun c => Address.toNat c.produced) words calls (fun r _ => r.measured_bounds.2.2.2)
    exact fun h mem => (Nat.le_add_left _ _).trans (amount h mem).le

end SP1Clean.BoundaryPayload
