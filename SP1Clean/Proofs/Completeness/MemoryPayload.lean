module

public import SP1Clean.Proofs.Completeness.MixedMemoryRecords
public import SP1Clean.Soundness.Grounding.MemoryCell
import SP1Clean.Semantics.Resources.HostPayloadChange

/-! # Live byte counts on real Memory transfers

A pulled or posted RAM word accounts for its eight little-endian octets. Register
operands contribute zero. Summing changes over one retirement permits padding writes,
clears and value-preserving accesses without bounding artificial intermediate states.
-/

public section

namespace SP1Clean.TraceGen.MemoryHistoryAccess
open Semantics Soundness

/-- Number of nonzero little-endian bytes in a Memory-bus word. -/
@[expose] def liveOctets (word : BitVec 64) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 => (Word.toBytes word)[i] ≠ 0).card

private abbrev cells : Nat := 2 ^ 45
private abbrev key (i : Nat) : MemLoc := .ram (BitVec.ofNat 61 i)

/-- Count the live bytes in the complete represented RAM window, ignoring registers.
Both physical transfer histories and sparse snapshot edits use this measure. -/
noncomputable def wordPayload (values : LocationValues) : ℕ :=
  ∑ i ∈ Finset.range cells, liveOctets ((values (key i)).getD 0)

/-- Expand the occupancy measure without unfolding the representation of RAM keys. -/
theorem wordPayload_eq_sum (values : LocationValues) :
    wordPayload values =
      ∑ i ∈ Finset.range (2^45), liveOctets ((values (.ram (BitVec.ofNat 61 i))).getD 0) := by
  rfl

/-- Only the RAM part of a touched record can change the represented memory payload. -/
@[expose] def payloadCost : MemLoc → BitVec 64 → ℕ
  | .reg _, _ => 0
  | .ram cell, word => if cell.toNat < 2^45 then liveOctets word else 0

/-- Replacing one known location changes the live byte count by its exact payload delta. -/
theorem wordPayload_update (values : LocationValues) (loc : MemLoc) (old new : BitVec 64)
    (read : values loc = some old) :
    wordPayload (Function.update values loc (some new)) + payloadCost loc old =
      wordPayload values + payloadCost loc new := by
  classical
  cases loc with
  | reg r =>
    simp [wordPayload, key, payloadCost, Function.update_of_ne]
  | ram cell =>
    let n := cell.toNat
    have atKey : key n = .ram cell := by simp [key,n]
    have inject {i : Nat} (inside : i ∈ Finset.range cells) (equal : key i = .ram cell) : i = n := by
      obtain same := congrArg BitVec.toNat (MemLoc.ram.inj equal)
      have bound := Finset.mem_range.mp inside
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^61 by dsimp [cells] at bound; omega)] using same
    by_cases inside : n ∈ Finset.range cells
    · have saved : ∑ i ∈ (Finset.range cells).erase n, liveOctets (((Function.update values (.ram cell) (some new)) (key i)).getD 0) =
          ∑ i ∈ (Finset.range cells).erase n, liveOctets ((values (key i)).getD 0) := by
        apply Finset.sum_congr rfl
        intro i member
        rcases Finset.mem_erase.mp member with ⟨other, bound⟩
        rw [Function.update_of_ne (fun eq => other (inject bound eq))]
      unfold wordPayload
      rw [← Finset.sum_erase_add _ _ inside, ← Finset.sum_erase_add _ (fun i => liveOctets ((values (key i)).getD 0)) inside,
        saved, atKey, Function.update_self, read]
      simp only [payloadCost, show cell.toNat < 2^45 from Finset.mem_range.mp inside, ite_true]
      exact Nat.add_right_comm _ _ _
    · have saved : wordPayload (Function.update values (.ram cell) (some new)) = wordPayload values := by
        apply Finset.sum_congr rfl
        intro i member
        rw [Function.update_of_ne (by intro equal; exact inside ((inject member equal) ▸ member))]
      simp only [saved, payloadCost, show ¬cell.toNat < 2^45 from fun lt => inside (Finset.mem_range.mpr lt), ite_false]

private theorem total_eq (state : ExecutionState)
    (present : ∀ a < NativeLayout.sailMemory.upper, (state.sail.mem.get? a).isSome) :
    state.memorySupport.card = wordPayload (locContent state.sail) := by
  classical
  have below {a : Nat} (member : a ∈ state.memorySupport) : a < 2^48 :=
    Finset.mem_range.mp (Finset.mem_filter.mp member).1
  rw [Finset.card_eq_sum_card_fiberwise (f := (· / 8)) (t := Finset.range cells)
    (fun a member => Finset.mem_range.mpr (show a / 8 < cells by have := below member; dsimp [cells]; omega))]
  apply Finset.sum_congr rfl
  intro n bound
  let cell : RamCell := BitVec.ofNat 61 n
  have small : n < 2^45 := Finset.mem_range.mp bound
  have nat : cell.toNat = n := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  have base : cell.baseAddr.toNat = n * 8 := (RamCell.baseAddr_toNat cell).trans (congrArg (· * 8) nat)
  obtain ⟨word, got⟩ := Option.isSome_iff_exists.mp (ramWord64?_isSome_of_present state.sail cell.baseAddr (fun i hi => by
    rw [base]
    exact present _ (show n * 8 + i < 2^48 by omega)))
  have read (i : Fin 8) : state.sail.mem.get? (n * 8 + i.val) = some (Word.toBytes word)[i] := by
    simpa only [base] using byte_of_ramWord64?_eq_some got i
  change _ = liveOctets ((ramWord64? state.sail cell.baseAddr).getD 0)
  rw [got, Option.getD_some]
  let offset (a : ℕ) : Fin 8 := ⟨a % 8, Nat.mod_lt _ (by decide)⟩
  let address (i : Fin 8) := n * 8 + i.val
  have here (i : Fin 8) : address i ∈ state.memorySupport ↔ (Word.toBytes word)[i] ≠ 0 := by
    have upper : address i < NativeLayout.sailMemory.upper := by change n * 8 + i.val < 2^48; have := i.isLt; omega
    simp only [ExecutionState.memorySupport, Finset.mem_filter, Finset.mem_range, upper, true_and]
    rw [show state.sail.mem.get? (address i) = _ from read i]
    simp
  apply Finset.card_nbij' offset address
  · intro a member
    obtain ⟨live, keyEq⟩ := Finset.mem_filter.mp member
    have same : address (offset a) = a := by dsimp only [address,offset]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (here _).mp (same.symm ▸ live)⟩
  · intro i member
    refine Finset.mem_filter.mpr ⟨(here i).mpr (Finset.mem_filter.mp member).2, ?_⟩
    dsimp only [address]
    have := i.isLt
    omega
  · intro a member
    have keyEq := (Finset.mem_filter.mp member).2
    dsimp only [address,offset]
    omega
  · intro i _
    apply Fin.ext
    dsimp only [offset,address]
    have := i.isLt
    omega

/-- The number of live represented bytes is the sum of the eight-byte word payloads
over the addressable RAM window. This identifies the measure for physical history cuts. -/
theorem memorySupport_eq_word_sum (state : ExecutionState)
    (present : ∀ a < NativeLayout.sailMemory.upper, (state.sail.mem.get? a).isSome) :
    state.memorySupport.card =
      ∑ i ∈ Finset.range (2^45), liveOctets ((locContent state.sail (.ram (BitVec.ofNat 61 i))).getD 0) :=
  total_eq state present

/-- Grouping the complete transfer list by retirement gives the exact change to
live bytes, even when a hint read overwrites many full words. -/
theorem Transfers.memorySupport_balance {before after : ExecutionState} {f g : AccessFrontier}
    {records : List MemoryHistoryAccess}
    (valid : Transfers f g (locContent before.sail) (locContent after.sail) records)
    (incoming : ∀ a < NativeLayout.sailMemory.upper, (before.sail.mem.get? a).isSome)
    (outgoing : ∀ a < NativeLayout.sailMemory.upper, (after.sail.mem.get? a).isSome) :
    after.memorySupport.card + (records.map fun r => payloadCost r.loc r.pulled).sum =
      before.memorySupport.card + (records.map fun r => payloadCost r.loc r.pushed).sum := by
  rw [total_eq before incoming, total_eq after outgoing]
  exact valid.account wordPayload payloadCost wordPayload_update

end SP1Clean.TraceGen.MemoryHistoryAccess
