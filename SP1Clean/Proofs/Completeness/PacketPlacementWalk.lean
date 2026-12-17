module

public import SP1Clean.Proofs.Completeness.WriteWindowTape
import SP1ToMathlib.MultisetWalk.Indexed

/-! # Byte-position continuity across a single WRITE buffer

The last selected byte in one aligned word is the predecessor of the first byte in
the next. An empty window contributes no transition. This includes the unaligned
zero-length read and a buffer ending exactly at the 48-bit address limit.
-/

public section

namespace SP1Clean.WriteEffects
open Soundness Semantics TraceGen.WriteObservations
variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]
local notation "F" => ZMod p

/-- The placement after consuming a prefix uses its last guest address and its one-past
destination index. The zero prefix uses the predecessor of the first guest address. -/
@[expose] def placementAt (clk : Nat) (sink : F) (owner : fields 3 F) (address start used : Nat) : Placement F :=
  ⟨Address.ofNat clk,sink,owner,Address.ofNat (address - 1 + used),Address.ofNat (start + used)⟩

private def consumed (address length i : Nat) := min length (8 * (address / 8 + i) - address)

/-- The nonempty group rows of a native packet walk all of its bytes exactly once. -/
theorem packetGroups_walk (clk address length : Nat) (sink : F) (owner : fields 3 F)
    (buffer : List (BitVec 64)) (start : Nat) (dest : Bytes) (positive : 0 < address)
    (top : address + length ≤ 2^48) (count : buffer.length = wordCount address length) :
    Multiset.Walk.IsWalk (fun r : Group F => (r.previous,r.next))
      (placementAt clk sink owner address start 0) (placementAt clk sink owner address start length)
      ((packetGroups clk address length sink owner buffer start dest).filter (fun r => decide (r.plan.nonempty = 1))) := by
  let point := fun i => placementAt clk sink owner address start (consumed address length i)
  let make := fun (x : BitVec 64 × Nat) =>
    let w := address/8+x.2
    let (first,size) := window address length w
    let octets := (WordRow.populate (p := p) ⟨Address.ofNat (8*w), Address.ofNat clk, Semantics.bitVecToWord x.1⟩).octets
    Group.populate octets sink owner first size (start+(8*w+first-address)) dest
  let select := fun x => if (make x).plan.nonempty = 1 then some (make x) else none
  have first : consumed address length 0 = 0 := by dsimp only [consumed]; omega
  have last : consumed address length buffer.length = length := by rw [count]; dsimp only [consumed,wordCount]; omega
  have steps (i : Nat) (x : BitVec 64) (present : buffer[i]? = some x) :
      match select (x,i) with
      | none => point i = point (i+1)
      | some g => (g.previous,g.next) = (point i,point (i+1)) := by
    let w := address / 8 + i
    let f := (window address length w).1
    let n := (window address length w).2
    have inside := (List.getElem?_eq_some_iff.mp present).1
    rw [count] at inside
    change i < (address % 8 + length + 7)/8 at inside
    have prev : 8*w + f = address + consumed address length i := by dsimp only [w,f,window,consumed]; omega
    have next : consumed address length i + n = consumed address length (i+1) := by dsimp only [w,n,window,consumed]; omega
    have keyBound : 8*w < 2^48 := by dsimp only [w]; omega
    have win := (window_spec address length w).2.1
    change f+n ≤ 8 at win
    by_cases nonempty : n = 0
    · have no : (make (x,i)).plan.nonempty ≠ 1 := by change (if n=0 then 0 else 1 : F) ≠ 1; simp [nonempty]
      simp only [select,ite_eq_right no]
      have equal : consumed address length i = consumed address length (i+1) := by omega
      exact congrArg (placementAt clk sink owner address start) equal
    · have yes : (make (x,i)).plan.nonempty = 1 := by change (if n=0 then 0 else 1 : F) = 1; simp [nonempty]
      simp only [select,ite_eq_left yes]
      have lo : Address.toNat (Address.ofNat (p := p) (8*w)) = 8*w := Address.toNat_ofNat _ keyBound
      have hi : Address.offset (Address.ofNat (p := p) (8*w)) ((f+n-1 : Nat) : F) = Address.ofNat (8*w+(f+n-1)) :=
        Address.offset_ofNat _ _ (by omega)
      change (⟨Address.ofNat clk,sink,owner,Address.ofNat (Address.toNat (Address.ofNat (p := p) (8*w))+f-1),
          Address.ofNat (start+(8*w+f-address))⟩,
        ⟨Address.ofNat clk,sink,owner,Address.offset (Address.ofNat (8*w)) ((f+n-1 : Nat) : F),
          Address.ofNat (start+(8*w+f-address)+n)⟩) = (point i,point (i+1))
      rw [lo,hi]
      dsimp only [point,placementAt]
      congr 3 <;> omega
  have walk := Multiset.Walk.of_filterMap_zipIdx (fun g : Group F => (g.previous,g.next)) select point buffer 0
    (by
      intro i x used
      simp only [Nat.zero_add]
      have step := steps i x used
      cases pick : select (x,i) <;> simpa only [pick] using step)
  change Multiset.Walk.IsWalk _ (placementAt _ _ _ _ _ (consumed address length 0))
    (placementAt _ _ _ _ _ (consumed address length (0+buffer.length))) _ at walk
  rw [Nat.zero_add,first,last] at walk
  change Multiset.Walk.IsWalk _ _ _ ((buffer.zipIdx.map make).filter _)
  rw [← List.filterMap_eq_filter,List.filterMap_map]
  simpa only [Function.comp_def,Option.guard,decide_eq_true_eq,select] using walk

end SP1Clean.WriteEffects
