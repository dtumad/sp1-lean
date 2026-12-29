module

public import CleanArkLib.CommittedMemory
import ToClean.Air.NeutralScan
meta import CleanArkLib.CommittedMemory
meta import ToClean.Air.NeutralScan

/-! # Executable private memory traces at a single public installation -/

namespace CleanArkLibTest.MemoryCases

open Clean.Air.Flat.MemoryExample CleanArkLib.Memory

-- A backend requiring an empty verifier cannot take this example unchanged.
-- The initial and final states both participate, even with zero private rows.
example : ensemble.verifier ≠ .empty F Header := by
  intro eq
  have count := congrArg (fun v => v.circuitOperations.interactions.length) eq
  exact (by decide : (2 : Nat) ≠ 0) count

private def leftWrite : Access := ⟨false, true, 7⟩
private def leftRead : Access := ⟨false, false, 7⟩
private def rightRead : Access := ⟨true, false, 2⟩
private def input : Header F := ((1, 2), 3, 7, 2)

-- Fixed challenges exercise the verifier. Soundness quantifies over the sampler.
private def points : Challenge 3 := fun j i => (i.val + j.val + 1 : Nat)

private def masked (header : Header F) (cells : Assignment) : Bool :=
  let source := Clean.Air.Flat.SlotEnsemble.channelSource ensemble caps
  source.checkMasked ⟨ensemble.channels.attach, List.mem_attach _⟩
    (Clean.Air.Flat.SlotEnsemble.checkLocal ensemble caps header) cells points

/-- Test that the extractor distinguishes private access sequences with a common
header and that the exact, challenged and masked checks all accept. -/
public def roundTrip (header : Header F) (events : List Access) : Bool :=
  (encode? header events).any fun cells =>
    cells.toArray.size == 33 && check header cells && extract cells == events &&
      verify header cells points && masked header cells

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
#guard verify input reordered points && masked input reordered
#guard extract reordered == [leftWrite, leftRead, rightRead]

-- Bypass the compiler to submit a stale read. Its own row is locally valid at
-- the old state, but the channel cannot link that state to the preceding write.
private def stale := pack (witnessOfRows input [first, ((1, 1, 2), 0, 0, 1), third] (by decide))
#guard Clean.Air.Flat.SlotEnsemble.checkLocal ensemble caps input stale
#guard !check input stale && !verify input stale points && !masked input stale

-- One bad challenge really can accept an unbalanced opening. Every factor
-- vanishes at this point, so testing the cleared numerator alone loses the error.
#guard verify input stale (fun _ _ => 0 : Challenge 1)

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
#guard !check input gap && !verify input gap points && !masked input gap
#guard !verify input (reordered.setIfInBounds 5 2) points

-- A forged header cannot justify a different final value at the untouched address.
#guard !check ((1, 2), 3, 7, 8) reordered
#guard !verify ((1, 2), 3, 7, 8) reordered points

-- Empty memory keeps both verifier sites and all eight zero-weight occurrences.
-- Data under a valid zero mask do not alter the relation.
private def emptyCase : Bool :=
  let header : Header F := ((1, 2), 0, 1, 2)
  (encode? header []).any fun cells =>
    let changed := cells.setIfInBounds 32 8
    let source := Clean.Air.Flat.SlotEnsemble.channelSource ensemble caps
    let stateRows := source.read ⟨state.toRaw, List.mem_cons_self⟩ changed
    stateRows.2.toList.length == 10 && stateRows.2.toList.countP (· != 0) == 2 &&
      verify header changed points && masked header changed

#guard emptyCase

end CleanArkLibTest.MemoryCases
