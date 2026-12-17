module

meta import SP1Clean.Semantics.Memory.PatchIntervals
meta import SP1Clean.Semantics.Memory.WordIntervals
public import SP1Clean.Semantics.Memory.PatchIntervals
import SP1Clean.Semantics.Memory.WordIntervals
import SP1Clean.Semantics.Memory.SailMemory

/-! # Sparse memory lookup and Sail-map regressions -/

public section

namespace SP1CleanTest.Core.MemoryIntervals

open SP1Clean.Semantics

private def memory : ByteMemory := ⟨[(7, 42), (0, 13), (7, 9), (15, 255), (16, 99)]⟩

example : (memory.changePoints 16).sort = [1, 7, 8, 15] := by
  native_decide

/-- Newer zero writes erase old nonzero values; redundant/out-of-window history costs no rows. -/
private def zeroHistory : ByteMemory :=
  ⟨[(7, 0), (7, 255), (16, 1), (0, 0)] ++ List.replicate 64 (7, 0)⟩

example : (zeroHistory.intervals 16) = [⟨0, 16, 0⟩] := by native_decide

example : (List.range 17).map (fun query =>
    (memory.intervalAt? 16 query).map (·.value)) =
    [some 13, some 0, some 0, some 0, some 0, some 0, some 0, some 42,
      some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 255, none] := by
  native_decide

example : memory.intervals 16 =
    [⟨0, 1, 13⟩, ⟨1, 7, 0⟩, ⟨7, 8, 42⟩, ⟨8, 15, 0⟩, ⟨15, 16, 255⟩] := by
  native_decide

example : (ByteMemory.mk [(0, 9), (1, 9), (2, 9)]).intervals 4 = [⟨0, 3, 9⟩, ⟨3, 4, 0⟩] := by
  native_decide

example : memory.intervals 0 = [] := by native_decide

example : (memory.intervalAt? 0 0).isSome = false := by native_decide

example : ((ByteMemory.mk []).intervalAt? (2 ^ 48) (2 ^ 48 - 1)).map (·.value) = some 0 := by
  native_decide

example : ((ByteMemory.mk []).intervalAt? (2 ^ 48) (2 ^ 48)).isSome = false := by native_decide

example : (memory.toSailMemory 16).get? 7 = some 42 := by native_decide

example : (memory.toSailMemory 16).get? 16 = none := by native_decide

example : ((memory.writeBytes 6 [1, 2, 3]).toSailMemory 16).get? 7 = some 2 := by native_decide

/-- Equal mixed-byte words form a single run. Newer zero entries and out-of-window bytes
leave its value and endpoints unchanged. -/
def repeatedWords : ByteMemory :=
  ⟨[(0,1),(7,128),(8,1),(15,128),(16,0),(16,255),(25,255)]⟩

example : (repeatedWords.wordPartition 3).rows = [⟨0,2,0x8000000000000001⟩, ⟨2,3,0⟩] := by
  native_decide

example : (repeatedWords.wordPartition 0).rows = [] := by native_decide

/-- The entire zero-filled guest range shares one fixed row even at the full 48-bit byte limit. -/
example : ((ByteMemory.mk [(7,42)]).wordPartition (2^45)).rows =
    [⟨0,1,0x2a00000000000000⟩, ⟨1,2^45,0⟩] := by native_decide

/-- A full changed word starts and ends between two public zero runs. The unchanged
endpoints of the complete window cannot hide its two interior boundaries. -/
private def wordSource : MemorySnapshot := ⟨Vector.replicate 32 0, ⟨[]⟩⟩
private def middle : List (MemLoc × BitVec 64) := [(.ram 1, 0x0707070707070707)]

example : ([⟨0,8,0⟩, ⟨8,16,7⟩, ⟨16,24,0⟩, ⟨0,24,0⟩, ⟨9,16,7⟩, ⟨16,25,0⟩] : List MemoryInterval).map
    (wordSource.checkInterval 24 middle) = [true,true,true,false,false,false] := by native_decide

/-- A later binding in the list is shadowed, and a register with the same numeric
index has no RAM edges. A zero-length window admits no interval. -/
example : wordSource.checkInterval 24 ((.reg 1, 3) :: (.ram 1, 0) :: middle) ⟨0,24,0⟩ = true ∧
    wordSource.checkInterval 0 middle ⟨0,0,0⟩ = false := by native_decide

end SP1CleanTest.Core.MemoryIntervals
