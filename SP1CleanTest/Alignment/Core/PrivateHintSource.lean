import SP1Clean.Export.PrivateHintSource

/-! # Private queue and weighted publication regressions -/

namespace SP1CleanTest.PrivateHintSource
open SP1Clean SP1Clean.Semantics SP1Clean.Semantics.HintQueue SP1Clean.HostHintQueue
open PrivateSource Circuit Air.Flat

private abbrev Fp := ZMod SP1Prime
private def buffers : List Bytes := [[1,2,3,4,5,6,7,8],[]]
private def queue := pack 2 8 buffers

example : hints queue = buffers := by native_decide
example : hints (pack 0 0 []) = [] := by native_decide
example : hints (pack 1 0 [[]]) = [[]] := by native_decide

private def first : WordRecord Fp := WordRecord.encode 2 buffers[0]! 0
private def lastWord : WordRecord Fp := WordRecord.encode 2 buffers[0]! 1
private def empty : WordRecord Fp := WordRecord.encode 1 [] 0

private def uses : SourcePorts 2 8 6 Fp :=
  (queue,#v[(first,7),(first,-7),(lastWord,3),(empty,2),(empty,-1),(0,0)])

/-- Exercise the executable source check and native builder on cancellation,
repeated records and an absent message at zero multiplicity. -/
private def counts? : Option (List Fp) :=
  let xs := hints uses.1
  if ok : (sourceCircuit 2 8 6).Spec uses then
    if range : xs.length + (xs.map List.length).sum < 2^48 then
      let t := rebuild uses ok range (.empty Fp)
      some ((StaticTable.payloadPorts WordRecord t).map Prod.snd)
    else none
  else none

example : counts? = some [1,0,3,0] := by native_decide

end SP1CleanTest.PrivateHintSource
