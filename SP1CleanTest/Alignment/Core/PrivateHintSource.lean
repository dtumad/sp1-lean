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

private theorem ok : (sourceCircuit 2 8 6).Spec uses := by
  rw [sourceCircuit_spec]
  refine ⟨valid_pack (xs := buffers) (by unfold Fits; native_decide), ?_⟩
  simp only [uses, Vector.toList_mk, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold Contains
  native_decide

/-- Exercise the actual native table builder on cancellations, repeated records
and an absent message at zero multiplicity. -/
private def result : List (WeightedWord Fp) :=
  StaticTable.payloadPorts WordRecord (rebuild uses ok (by unfold InRange; native_decide) (.empty Fp))

example : (result.map Prod.snd) = [1,0,3,0] := by native_decide

end SP1CleanTest.PrivateHintSource
