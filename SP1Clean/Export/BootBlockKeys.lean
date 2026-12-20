/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Native.Operations.WriteBlockSource
public import SP1Clean.Math.SP1Field
public import Mathlib.Data.List.Nodup

/-! # Distinct keys of the WRITE block provider

Equal byte strings can appear at many positions. The owner and block index
distinguish their actual rows, so every real row has eligibility one.
-/

public section

namespace SP1Clean.Export.BootBlockRows

open Semantics WriteEffects

private def hookKeys (z : HookReply × Nat) : List StreamKey :=
  .request z.2 :: z.1.hints.zipIdx.map fun y => .returned z.2 y.2

private def owner : StreamKey → Option Nat
  | .request r | .returned r _ => some r
  | _ => none

private theorem hook_owner (z : HookReply × Nat) (key : StreamKey) (h : key ∈ hookKeys z) :
    owner key = some z.2 := by
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl

private theorem distinct (s : WriteStreams) : ((buffers s).map Prod.fst).Nodup := by
  have keys : (buffers s).map Prod.fst =
      [.stdout, .stderr, .publicOutput] ++ s.hooks.zipIdx.flatMap hookKeys := by
    rw [buffers, List.map_append, List.map_flatMap]
    refine congrArg₂ List.append rfl (List.flatMap_congr ?_)
    rintro ⟨reply, r⟩ _
    rw [List.map_cons, List.map_map, hookKeys]
    refine congrArg (List.cons _) (List.map_congr_left ?_)
    rintro ⟨bytes, i⟩ _
    rfl
  rw [keys, List.nodup_append']
  refine ⟨by simp, ?_, ?_⟩
  · have replies : (s.hooks.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    rw [List.nodup_flatMap]
    refine ⟨?_, (List.pairwise_map.mp replies).imp ?_⟩
    · intro z _
      have hints : (z.1.hints.zipIdx.map fun y => StreamKey.returned z.2 y.2).Nodup := by
        apply List.Nodup.of_map (fun k => k.coordinates.2.2)
        rw [List.map_map]
        change (z.1.hints.zipIdx.map Prod.snd).Nodup
        rw [List.zipIdx_map_snd]
        exact List.nodup_range' _
      simp [hookKeys, hints]
    · intro a b diff key left right
      exact diff (Option.some.inj ((hook_owner a key left).symm.trans (hook_owner b key right)))
  · intro k out rest
    obtain ⟨z, _, h⟩ := List.mem_flatMap.mp rest
    have impossible := hook_owner z k h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at out
    rcases out with rfl | rfl | rfl <;> cases impossible

private def position (b : StreamBlock SP1Field) : (Nat × Nat × Nat) × Nat :=
  ((b.stream.val, Address.toNat b.reply, Address.toNat b.hint), Address.toNat b.index)

private theorem key_injective : Function.Injective StreamKey.coordinates := by
  intro k other same
  cases k <;> cases other <;> simp_all [StreamKey.coordinates]

/-- Every typed owner contributes an ordered sequence of distinct block indices. -/
theorem nodup_blocks (s : WriteStreams) (ok : inventoryOK s = true) :
    (dataBlocks (p := SP1Prime) s).Nodup := by
  have decode (z : StreamKey × Bytes) (mem : z ∈ buffers s) (i : Nat)
      (inside : i ∈ List.range (blockCount z.2)) :
      position (encodeBlock z.1 z.2 i) = (z.1.coordinates, i) := by
    have bound := List.mem_range.mp inside
    unfold blockCount at bound
    have facts := encodeBlock_fields (p := SP1Prime) s ok ((buffers_iff ..).mp mem)
      (index := i) (by omega)
    rw [position, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1]
  let render (z : StreamKey × Bytes) :=
    (List.range (blockCount z.2)).map (encodeBlock (p := SP1Prime) z.1 z.2)
  change ((buffers s).flatMap render).Nodup
  rw [List.nodup_flatMap]
  constructor
  · intro z mem
    apply List.nodup_range.map_on
    intro i hi j hj eq
    have same := congrArg position eq
    rw [decode z mem i hi, decode z mem j hj] at same
    exact (Prod.mk.inj same).2
  · have keys := List.pairwise_map.mp (distinct s)
    apply (List.Pairwise.and_mem.mp keys).imp
    intro a b h row ha hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hb
    have same := congrArg position eq
    rw [decode b h.2.1 j hj, decode a h.1 i hi] at same
    exact h.2.2 (key_injective (Prod.mk.inj same).1.symm)

end SP1Clean.Export.BootBlockRows
