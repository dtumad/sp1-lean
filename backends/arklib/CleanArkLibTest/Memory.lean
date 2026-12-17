module

import CleanArkLib.Memory
meta import CleanArkLib.Memory

/-! # Executable private memory traces at a single public installation -/

open Clean

namespace CleanArkLibTest.MemoryCases

open Air.Flat.MemoryExample CleanArkLib.Memory

private def leftWrite : Access := ⟨false, true, 7⟩
private def leftRead : Access := ⟨false, false, 7⟩
private def rightRead : Access := ⟨true, false, 2⟩
private def input : Header F := ((1, 2), 3, 7, 2)

-- Two different private access sequences share one header. The extractor must
-- distinguish them even though the public statement and allocation coincide.
private def roundTrip (header : Header F) (events : List Access) : Bool :=
  (encode? header events).any fun cells =>
    cells.toArray.size == 33 && check header cells && extract cells == events

#guard roundTrip input [leftWrite, leftRead, rightRead]
#guard roundTrip input [rightRead, leftWrite, leftRead]
#guard roundTrip ((1, 2), 0, 1, 2) []
#guard roundTrip ((1, 2), 4, 7, 3) [leftWrite, ⟨true, true, 3⟩, leftRead, ⟨true, false, 3⟩]

-- Capacity and read checks must apply during compilation as well as verification.
#guard (encode? ((1, 2), 5, 1, 2) (List.replicate 5 rightRead)).isNone
#guard (encode? input [leftWrite, ⟨false, false, 1⟩, rightRead]).isNone

private def first : Row F := ((0, 1, 2), leftWrite.code)
private def second : Row F := ((1, 7, 2), leftRead.code)
private def third : Row F := ((2, 7, 2), rightRead.code)

-- Read the rows in another physical order. A verifier assuming table order
-- would reject them. A physical-order extractor would recover the wrong labels.
private def reordered := pack (witnessOfRows input [third, first, second] (by decide))
#guard check input reordered
#guard extract reordered == [leftWrite, leftRead, rightRead]

-- Bypass the compiler to submit a stale read. Its own row is locally valid at
-- the old state, but the channel cannot link that state to the preceding write.
#guard !check input (pack (witnessOfRows input
  [first, ((1, 1, 2), 0, 0, 1), third] (by decide)))

-- The State ledger alone would balance if a read could write its claimed value.
#guard !check ((1, 2), 1, 7, 2) (pack (witnessOfRows ((1, 2), 1, 7, 2)
  [((0, 1, 2), leftRead.code)] (by decide)))

-- An address of two would interpolate the cells to 3. Its read equation
-- and both State messages can match despite the nonbinary selector.
#guard !check ((1, 2), 1, 16, 4) (pack (witnessOfRows ((1, 2), 1, 16, 4)
  [((0, 1, 2), 2, 0, 3)] (by decide)))

-- Clearing the third of four flags leaves exactly the three valid accesses
-- after compaction. The prefix check must still reject this submission.
private def gap := (pack (witnessOfRows input [first, second, third, third] (by decide))).setIfInBounds 7 0
#guard !check input gap

-- A forged header cannot justify a different final value at the untouched address.
#guard !check ((1, 2), 3, 7, 8) reordered

end CleanArkLibTest.MemoryCases
