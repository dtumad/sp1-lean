import SP1Clean.Export.BootWordCells
import SP1CleanTest.Alignment.Core.LocalAssertion
import ToClean.Air.EnsembleCheck

/-! # Word boundaries, physical order and compact key collisions -/

namespace SP1CleanTest.Core.BootHintWords
open Circuit Air.Flat Gadgets SP1Clean SP1Clean.Semantics.HintQueue SP1Clean.Export
open BootWordOrder BootWordKey

private def bytes : List (BitVec 8) := [1, 2, 3, 4, 5, 6, 7, 8]
private def tape := ByteChunks.append
  (ByteChunks.pack (p := SP1Prime) 9 [bytes]) (ByteChunks.pack 5 [[], [0, 9]])

private def first : WordRecord Fp := WordRecord.encode 1 [0, 9] 0
private def emptyHint : WordRecord Fp := WordRecord.encode 2 [] 0
private def aligned : WordRecord Fp := WordRecord.encode 3 bytes 0
private def finalWord : WordRecord Fp := WordRecord.encode 3 bytes 1

private def paid (rs : List (WordRecord Fp)) : Bool :=
  checkLogUpBalance (PackedRows.messages BootWordCells.channel
    (BootWordScan.candidates (ByteChunks.slots tape)) (rs.map (fun r => (1, compact r))))

example : paid [first, emptyHint, aligned, finalWord] = true := by native_decide
example : paid [first, emptyHint, aligned] = false := by native_decide
example : paid [first, emptyHint, {aligned with isLast := 1}, finalWord] = false := by native_decide

-- An order-free ledger accepts this permutation. The adjacent comparator rejects it.
example : paid [first, emptyHint, finalWord, aligned] = true := by native_decide
private def ordered (x y : WordRecord Fp) : Bool :=
  let b : PackedRows.Bank WordRecord 2 Fp := (#v[1, 1], #v[x, y])
  checkLocal (WordOrder.circuit true) (BootWordCheck.pair b 0)

example : ordered aligned finalWord = true := by native_decide
example : ordered finalWord aligned = false := by native_decide

-- The low two limbs of an address can encode an integer above the field size.
private def aliasWord : WordRecord Fp := {first with pointer := Address.ofNat (SP1Prime+1)}
example : paid [aliasWord, emptyHint, aligned, finalWord] = true := by native_decide

private def fits (r : WordRecord Fp) : Bool :=
  let slack := SP1Prime - 1 - Address.toNat r.pointer
  checkLocal AddressSum.circuit
    (⟨r.pointer, Address.ofNat slack, Address.ofNat (SP1Prime - 1)⟩ : AddressSum.Inputs Fp)

example : fits first = true := by native_decide
example : fits aliasWord = false := by native_decide

end SP1CleanTest.Core.BootHintWords
