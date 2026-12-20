module

public import SP1Clean.Proofs.Completeness.BatchBoundaryPayload
public import SP1Clean.Proofs.Operations.WriteClassifiedRoute
public import SP1Clean.Native.Operations.BoundaryPayloadHost
public import SP1Clean.Native.Operations.BoundaryPayloadRam
import Mathlib.Tactic.IntervalCases

/-! # Meaning of the physical signed contributions

The RAM receiver computes the exact measure used by the finite memory support
theorem. Host receipts at the classified WRITE or HINT_READ header give the same
consumed and produced amounts as the complete Sail/host retirement.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Semantics WriteEffects TraceGen

/-- Physical octet tests count exactly the eight lanes of the original Memory-bus word. -/
theorem WordCount.semantic (word : BitVec 64) : WordCount.count word = MemoryHistoryAccess.liveOctets word := by
  unfold WordCount.count MemoryHistoryAccess.liveOctets
  congr 1

/-- The exact natural signed change of one physically checked host receiver. -/
@[expose] def Host.change (r : Host SP1Field) : PayloadChange := ⟨Address.toNat r.consumed,Address.toNat r.produced⟩

private theorem unpack (a : fields 3 SP1Field) : #v[a[0],a[1],a[2]] = a := by
  ext i h
  interval_cases i <;> rfl

private theorem eight : Address.toNat (#v[8,0,0] : fields 3 SP1Field) = 8 := by decide
private theorem zero : Address.toNat (#v[0,0,0] : fields 3 SP1Field) = 0 := by decide

/-- The popped host item consists of its eight-byte length prefix and the original, unpadded length. -/
theorem Host.hint_change {r : Host SP1Field} (valid : r.Valid) (read : r.hint = 1) :
    r.change = ⟨8+Address.toNat r.length,0⟩ := by
  obtain ⟨_,_,_,_,spent,made⟩ := valid
  have removed := spent.2.2.2
  have added := made.2.2.2
  simp only [Host.spent,Host.made,Host.scaleLength,read,sub_self,zero_mul,add_zero,one_mul,mul_one,mul_zero,
    unpack,eight,zero] at removed added
  exact congrArg₂ PayloadChange.mk (by omega) (by omega)

/-- Both signed amounts are fixed by the actual five WRITE dispatch flags. -/
theorem Host.write_change_of_flags {r : Host SP1Field} (valid : r.Valid) (write : r.hint = 0) (route : WriteRoute)
    (classified : flagsFor r.route = routeFlags route) :
    r.change = route.payloadChange (Address.toNat r.length) := by
  obtain ⟨_,_,_,_,spent,made⟩ := valid
  have removed := spent.2.2.2
  have added := made.2.2.2
  rw [classified] at removed added
  cases route
  all_goals
    simp only [Host.spent,Host.made,Host.scaleLength,write,routeFlags,DispatchFlags.hook,sub_zero,sub_self,
      zero_mul,add_zero,zero_add,one_mul,mul_one,mul_zero,unpack,eight,zero] at removed added
    apply congrArg₂ PayloadChange.mk <;> omega

/-- All released routes, including each recognized hook descriptor, account for the exact semantic host change. -/
theorem Host.write_change {r : Host SP1Field} (valid : r.Valid) (write : r.hint = 0) (fd : BitVec 64)
    (classified : r.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field)) :
    r.change = (WriteRoute.ofDescriptor fd).payloadChange (Address.toNat r.length) :=
  r.write_change_of_flags valid write _ ((congrArg flagsFor classified).trans (semantic_flags fd))

end SP1Clean.BoundaryPayload
