module

public import SP1Clean.Export.NativeDispatchAccounting
public import SP1Clean.Semantics.Resources.HostPayloadChange
public import SP1Clean.Semantics.Resources.HintReadDemand
import SP1ToMathlib.MultisetWalk.Charges

/-! # Signed host payload over every prefix of the recovered native CPU walk

Each WRITE consumes its own authenticated guest length and route. Each HINT_READ
consumes exactly the unpadded item. All other retirements preserve host payload.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Machine Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding
  HostHintReadCPU HostHintReadLocal WriteSourceRegistry WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory
  OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

/-- The encoded item removed by a HINT_READ retirement, measured before guest padding. -/
@[expose] def hintDebit (e : ExecutionEvent) : ℤ := ((HintReadDemand.length? e).map fun (n : ℕ) => 8 + (n : ℤ)).getD 0

/-- Signed host work of the genuine WRITE route and full guest length. -/
@[expose] def dispatchDelta (d : Dispatch SP1Field) : ℤ :=
  let change := d.route.payloadChange d.request.header.length.toNat
  (change.produced : ℤ) - change.consumed

private theorem nonwrite {policy : HostPolicy} {program : Semantics.GuestProgram} {a b : ExecutionState} {e : ExecutionEvent}
    (step : ExecutionStep policy program a e b) (safe : HostFrameSafe e) :
    (b.host.payloadCost : ℤ) + hintDebit e = a.host.payloadCost := by
  cases step with
  | ordinary => simp [hintDebit,HintReadDemand.length?]
  | syscall ran =>
    obtain ⟨pc,exe,_,_,success,actual,_,rfl⟩ := HostState.step_observations ran
    obtain ⟨change,found,balance⟩ := HostState.run_payload_balance success
    rw [← actual] at balance
    change exe.kind.code ≠ SyscallKind.write.code at safe
    cases kind : exe.kind <;>
      simp [HostExecution.hostPayloadChange?,kind] at found
    case write => exact (safe (congrArg SyscallKind.code kind)).elim
    all_goals
      subst change
      simp only [hintDebit,HintReadDemand.length?,HostExecution.toEvent,kind,SyscallKind.code] at *
      norm_num at *
      omega

private theorem write_event_debit {c : GroundingCarrier (cpuBoundary w)} {d : Dispatch SP1Field} {i : Fin c.ordered.length}
    (issued : DispatchAt c i d) : hintDebit c.ordered[i.val].event = 0 := by
  obtain ⟨_,row,ordered,code,_⟩ := issued
  rw [ordered]
  have different : (syscallEventOfRow row).rawCode ≠ SyscallKind.hintRead.code := by
    change (HostCallChip.message row).code.toBitVec64 ≠ _
    rw [code]
    decide
  simp only [hintDebit,ExecutionRow.event,HintReadDemand.length?,ite_eq_right different,Option.map_none,Option.getD_none]

/-- The full decoded host size at a cut plus the items consumed by HINT_READ equals
the incoming size plus every classified WRITE contribution strictly before that cut. -/
theorem NativeRealizedExecution.host_payload_prefix {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {ds : List (Dispatch SP1Field)} {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length}
    {last : ExecutionState} {store : Store} (execution : NativeRealizedExecution w valid c paths last)
    (writes : SailWrites w valid c ds paths position) (tape : ObservedWriteTape w store ds)
    (reads : ∀ d ∈ ds, RealizedWriteInput paths image source target store d)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {cut : ℕ} (within : cut ≤ c.ordered.length) {current : ExecutionState}
    (there : c.pairedTrajectory valid cut = some current) :
    (current.host.payloadCost : ℤ) + ((c.events.take cut).map hintDebit).sum = source.host.payloadCost +
      ((physicalDispatches (observed w)).map fun d =>
        if Address.toNat d.request.header.clock < c.timeline.start cut then dispatchDelta d else 0).sum := by
  let stamp (d : Dispatch SP1Field) := c.timeline.stepOf (Address.toNat d.request.header.clock)
  let cost (n : ℕ) : ℤ := ((c.pairedTrajectory valid n).map (fun s => (s.host.payloadCost : ℤ))).getD 0
  let meter (n : ℕ) := cost n - source.host.payloadCost + ((c.events.take n).map hintDebit).sum
  have ranked (k : Fin ds.length) : stamp ds[k.val] = (position k).val := by
    change c.timeline.stepOf _ = _
    rw [← (writes.atCall k).1]
    exact c.timeline.stepOf_eq le_rfl (c.timeline.start_lt_of_lt (Nat.lt_succ_self _))
  have sorted : ds.Pairwise (fun a b => stamp a < stamp b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj early
    rw [ranked ⟨i,hi⟩,ranked ⟨j,hj⟩]
    exact writes.increasing (show (⟨i,hi⟩ : Fin ds.length) < ⟨j,hj⟩ from early)
  have seen (i : Fin c.ordered.length) : c.events[i.val]? = some c.ordered[i.val].event := by
    simp only [ExecutionCarrier.events,List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some]
  have more (i : Fin c.ordered.length) : ((c.events.take (i.val+1)).map hintDebit).sum =
      ((c.events.take i.val).map hintDebit).sum + hintDebit c.ordered[i.val].event := by
    rw [List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp (seen i)).1,
      (List.getElem?_eq_some_iff.mp (seen i)).2,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have stateCost (n : ℕ) (st : ExecutionState) (atCut : c.pairedTrajectory valid n = some st) :
      cost n = st.host.payloadCost := by simp only [cost,atCut,Option.map_some,Option.getD_some]
  have active d (m : d ∈ ds) : meter (stamp d + 1) = meter (stamp d) + dispatchDelta d := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    let k : Fin ds.length := ⟨n,hn⟩
    let i := position k
    have pre : PrefixSteps c valid i.val := fun j early => execution.grounded j (early.trans i.isLt)
    have inputs := execution.grounded.cpu_inputs i i.isLt
    obtain ⟨a,bytes,b,before,after,read,effect,_,_⟩ := writes.cpu_step (native_replay_inputs w checked fit raw) k pre inputs.1 inputs.2
    obtain ⟨other,got,size,_⟩ := (reads ds[n] (List.getElem_mem hn)).2
    obtain rfl := Option.some.inj (read.symm.trans got)
    have balance := effect.payload_balance
    rw [size] at balance
    rw [ranked k]
    change cost (i.val+1) - _ + _ = cost i.val - _ + _ + _
    rw [stateCost _ _ before,stateCost _ _ after,more i,write_event_debit (writes.atCall k)]
    dsimp only [dispatchDelta,i,k] at balance ⊢
    omega
  have gap (n : ℕ) (hn : n < c.ordered.length) (absent : ∀ d ∈ ds, stamp d ≠ n) : meter (n+1) = meter n := by
    let i : Fin c.ordered.length := ⟨n,hn⟩
    obtain ⟨a,b,atCut,step⟩ := execution.path.step_at (seen i)
    have after : c.pairedTrajectory valid (i.val+1) = some b :=
      (executionTrajectory_succ _ _ _ _ (seen i)).trans
        ((congrArg (Option.bind · (fun st => replayStep? _ _ st c.ordered[i.val].event)) atCut).trans step.replay)
    have safe : HostFrameSafe c.ordered[i.val].event := by
      have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
      cases rowEq : c.ordered[i.val] with
      | instruction row => trivial
      | halt row =>
        rw [rowEq] at member
        change Word.toBitVec64 row.x5_memory.prev_value ≠ SyscallKind.write.code
        rw [(native_halt_inputs valid (native_replay_inputs w checked fit raw) member).code]
        decide
      | syscall row =>
        intro yes
        obtain ⟨k,eq,_⟩ := (writes.covers i).mp ⟨row,rowEq,yes⟩
        exact absent _ (List.getElem_mem k.isLt) ((ranked k).trans (congrArg Fin.val eq))
    have balance := nonwrite step safe
    change cost (i.val+1) - _ + _ = cost i.val - _ + _
    rw [stateCost _ _ atCut,stateCost _ _ after,more i]
    dsimp only [i] at balance ⊢
    omega
  have zero : meter 0 = 0 := by
    rw [show meter 0 = (source.host.payloadCost : ℤ) - source.host.payloadCost + 0 from rfl]
    omega
  have total := Multiset.Walk.sum_charges_before stamp dispatchDelta ds c.ordered.length meter sorted zero active gap cut within
  have atStamp (d) (m : d ∈ ds) : (stamp d < cut) ↔ (Address.toNat d.request.header.clock < c.timeline.start cut) := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    let k : Fin ds.length := ⟨n,hn⟩
    rw [ranked k,← (writes.atCall k).1]
    exact ⟨c.timeline.start_lt_of_lt,fun early => by
      by_contra! late
      exact (Nat.not_lt_of_ge (c.timeline.start_le_of_le late)) early⟩
  have rows := List.map_congr_left (fun d m => if_congr (atStamp d m) rfl rfl (x := dispatchDelta d) (y := (0 : ℤ)))
  rw [rows,(tape.exhaustive.map _).sum_eq] at total
  change cost cut - _ + _ = _ at total
  rw [stateCost _ _ there] at total
  omega

end SP1Clean.Export.WriteObservationAssembly
