module

meta import SP1Clean.Export.BootHintPorts
meta import SP1CleanTest.Alignment.Core.LocalAssertion
meta import ToClean.Air.EnsembleCheck
public import SP1Clean.Export.BootHintPorts
import SP1CleanTest.Alignment.Core.LocalAssertion
import ToClean.Air.EnsembleCheck

/-! # Empty hints, marker collisions, padding and address overflow -/

public section

open Clean

namespace SP1CleanTest.Core.BootHintNodes
open Air.Flat Circuit Gadgets SP1Clean SP1Clean.Export BootHintSpans

-- Public two-byte prefix, then an empty hint and a one-byte private suffix.
-- The spare slot follows the final boundary.
private def tape := ByteChunks.append
  (ByteChunks.pack (p := SP1Prime) 3 [[10, 11]]) (ByteChunks.pack 4 [[], [12]])

def balanced (ss : List (Span SP1Field)) : Bool :=
  let w := ByteChunks.weights tape
  let ports := BootHintCuts.ports [1, 1, 1, 0] (ss.map (const (M := Span))) (const (M := fields 8) w)
  checkLogUpBalance (ports.map (AbstractInteraction.eval (Environment.fromArray #[] (.empty SP1Field))))

-- Node order is reversed. Both the empty node and the padding row have zero length.
example : balanced [row 4 1, row 3 0, row 0 2, blank] = true := by native_decide

-- Same number of hints and same total bytes, but the first two lengths changed.
example : balanced [row 4 1, row 2 1, row 0 1, blank] = false := by native_decide

-- Repeating a boundary cannot account for the missing marker.
example : balanced [row 4 1, row 3 0, row 3 0, blank] = false := by native_decide

-- Offsets cannot wrap. Arithmetic is checked independently of the marker ledger.
private def plus (a b c : Nat) : Bool :=
  checkLocal AddressSum.circuit
    (⟨Address.ofNat a, Address.ofNat b, Address.ofNat c⟩ : AddressSum.Inputs SP1Field)

example : plus (2^48 - 2) 1 (2^48 - 1) = true := by native_decide
example : plus (2^48 - 1) 1 0 = false := by native_decide

-- Zero slots still have the same initial and terminal boundary.
example : checkLogUpBalance (BootHintCuts.ledger [] [] ++ BootHintBalance.marked
    (ByteChunks.weights (ByteChunks.pack (p := SP1Prime) 0 []))) = true := by native_decide

end SP1CleanTest.Core.BootHintNodes
