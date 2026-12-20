module

meta import SP1Clean.Export.BootSnapshotCells
meta import SP1Clean.Export.BootWordCells
meta import SP1CleanTest.Alignment.Core.LocalAssertion
import SP1Clean.Export.BootSnapshotCells
public import SP1Clean.Export.BootWordCells
import SP1CleanTest.Alignment.Core.LocalAssertion
import ToClean.Air.EnsembleCheck

/-! # Word boundaries, physical order and compact key collisions -/

public section

open Clean

namespace SP1CleanTest.Core.BootHintWords
open Circuit Air.Flat Gadgets SP1Clean SP1Clean.Semantics.HintQueue SP1Clean.Export
open BootWordOrder BootWordKey

def bytes : List (BitVec 8) := [1, 2, 3, 4, 5, 6, 7, 8]
private def tape := ByteChunks.append
  (ByteChunks.pack (p := SP1Prime) 9 [bytes]) (ByteChunks.pack 5 [[], [0, 9]])

private def first : WordRecord SP1Field := WordRecord.encode 1 [0, 9] 0
private def emptyHint : WordRecord SP1Field := WordRecord.encode 2 [] 0
private def aligned : WordRecord SP1Field := WordRecord.encode 3 bytes 0
private def finalWord : WordRecord SP1Field := WordRecord.encode 3 bytes 1

private def paid (rs : List (WordRecord SP1Field)) : Bool :=
  checkLogUpBalance (PackedRows.messages BootWordCells.channel
    (BootWordScan.candidates (ByteChunks.slots tape)) (rs.map (fun r => (1, compact r))))

example : paid [first, emptyHint, aligned, finalWord] = true := by native_decide
example : paid [first, emptyHint, aligned] = false := by native_decide
example : paid [first, emptyHint, {aligned with isLast := 1}, finalWord] = false := by native_decide

-- An order-free ledger accepts this permutation. The adjacent comparator rejects it.
example : paid [first, emptyHint, finalWord, aligned] = true := by native_decide
private def ordered (x y : WordRecord SP1Field) : Bool :=
  let b : PackedRows.Bank WordRecord 2 SP1Field := (#v[1, 1], #v[x, y])
  checkLocal (WordOrder.circuit true) (BootWordCheck.pair b 0)

example : ordered aligned finalWord = true := by native_decide
example : ordered finalWord aligned = false := by native_decide

-- The low two limbs of an address can encode an integer above the field size.
private def aliasWord : WordRecord SP1Field := {first with pointer := Address.ofNat (SP1Prime+1)}
example : paid [aliasWord, emptyHint, aligned, finalWord] = true := by native_decide

private def fits (r : WordRecord SP1Field) : Bool :=
  let slack := SP1Prime - 1 - Address.toNat r.pointer
  checkLocal AddressSum.circuit
    (⟨r.pointer, Address.ofNat slack, Address.ofNat (SP1Prime - 1)⟩ : AddressSum.Inputs SP1Field)

example : fits first = true := by native_decide
example : fits aliasWord = false := by native_decide

-- On the outgoing walk the bank order is the tape order. Dropping a
-- repeated buffer, swapping two different buffers or changing the byte
-- length of a zero-extended word must each disturb the ranked balance.
private def walk (all expected : List (List (BitVec 8))) : Bool :=
  let x := ByteChunks.pack (p := SP1Prime) 20 all
  let ys := (BootSnapshotOrder.rows expected).map fun r => ((1 : SP1Field), BootSnapshotKey.compact r)
  checkLogUpBalance (PackedRows.ledger BootSnapshotBank.channel (BootSnapshotBank.source x) ys)

example : walk [[], bytes, [], [0]] [[], bytes, [], [0]] = true := by native_decide
example : walk [[], bytes, [], [0]] [[], bytes, [0]] = false := by native_decide
example : walk [[], bytes, [], [0]] [[], [], bytes, [0]] = false := by native_decide
example : walk [[0]] [[]] = false := by native_decide
example : walk [] [] = true := by native_decide

-- Padding has no shape data, regardless of unused auxiliary values.
example :
    let b : PackedRows.Bank BootSnapshotOrder.Payload 1 SP1Field := (#v[0], #v[BootSnapshotOrder.encode bytes 0])
    BootSnapshotCells.entry b 0 = HostHintSnapshot.Shape.padding := by native_decide

end SP1CleanTest.Core.BootHintWords
