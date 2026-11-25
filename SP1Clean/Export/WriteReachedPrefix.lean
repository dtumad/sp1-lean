import SP1Clean.Export.WriteCpuVersions
import SP1Clean.Export.WriteCpuDispatch

/-! # Physical WRITE reads on the actual source-rooted paired Sail and host replay -/

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU WriteEffects
private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State F}
variable {w : EnsembleWitness (assembly image source target final)}

/-- The grounded step and frame facts already established at positions strictly before a
cut. This induction invariant has no obligation concerning the current step or later steps. -/
def PrefixSteps (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid) (n : Nat) : Prop :=
  ∀ i : Fin c.rows.length, i.val < n →
    let traj := c.trajectory valid
    let program := image.toGuestProgram valid
    let row := c.rows[i.val]
    Grounded program traj source.sail.realize c.timeline row ∧
      LocalStepFact program traj source.sail.realize c.timeline row ∧
      FrameFact program traj source.sail.realize c.timeline row

/-- A previously grounded prefix supplies the actual next paired replay state. Its complete
addressable Sail register and RAM contents are the original physical timestamped values.
The proof uses only earlier steps, so it also applies before the very first event. -/
theorem RealizedMemoryReplay.reached_prefix {paths : MemoryPaths} (replay : RealizedMemoryReplay w paths)
    (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid)
    {n : Nat} (within : n ≤ c.ordered.length) (earlier : PrefixSteps c valid n) :
    ∃ current, c.pairedTrajectory valid n = some current ∧
      ∀ loc, loc.busAddress < 2^48 → paths.wordAt source loc (c.timeline.start n) = locContent current.sail loc := by
  let facts := eventFacts (cpuBoundary w).data (cpuWords w)
  have initial := (LocalCore.public_contract_of_byte (cpuCore w) h.cpu.sourceChecks h.cpu.verifierByte).2.1.memory
  have held (loc : MemLoc) (bound : loc.busAddress < 2^48) :
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline loc (c.timeline.start n)
        (WriteObservationHistory.wordAt source.sail.memorySnapshot (c.ordered.map facts) n loc) := by
    apply (WriteObservationHistory.wordAt_prefix (clock := StateMsg.timeNat (initialBoundaryStateMessage (cpuBoundary w).publicInput))
      (program := image.toGuestProgram valid) (c.trajectory_zero valid) (initial.locContent_of_address_lt loc bound)
      (by simpa only [List.length_map] using within) ?_).2
    intro k before
    have physicalBound : k < (c.ordered.map facts).length := by simp only [List.length_map]; omega
    have rowBound : k < c.rows.length := c.aligned.length_eq ▸ physicalBound
    have align := c.aligned.get rowBound physicalBound
    have mem := List.getElem_mem (l := c.rows) rowBound
    have start := rowTimeline_pullTime_of_getElem? c.stateWalk (fun r m => (c.rowOK r m).timeGap) (List.getElem?_eq_getElem rowBound)
    exact ⟨c.rows[k],align.pullTime.symm,align.pushes.symm,start,c.timeStep _ mem k start,c.rowOK _ mem,earlier ⟨k,rowBound⟩ before⟩
  have existsCurrent := held (.reg 0) (by decide)
  change microValue _ _ _ (.reg 0) _ = some _ at existsCurrent
  rw [microValue_reg_pre (n := n) le_rfl (by omega)] at existsCurrent
  obtain ⟨sail,present,_⟩ := Option.bind_eq_some_iff.mp existsCurrent
  change (c.pairedTrajectory valid n).map ExecutionState.sail = some sail at present
  obtain ⟨current,atCut,eq⟩ := Option.map_eq_some_iff.mp present
  subst sail
  have atSail : c.trajectory valid n = some current.sail := congrArg (Option.map ExecutionState.sail) atCut
  exact ⟨current,atCut,fun loc bound => (replay.wordAt_cpu_prefix h c within loc bound).trans
    ((localValueAt_stepStart_iff atSail).mp (held loc bound)).symm⟩

private theorem sail_byte {paths : MemoryPaths} {time : Nat} {s : SailState}
    (agree : ∀ loc, loc.busAddress < 2^48 → paths.wordAt source loc time = locContent s loc)
    (address : Nat) (small : address < 2^48) {b : BitVec 8} (read : paths.byteAt source time address = some b) :
    s.mem.get? address = some b := by
  let cell : RamCell := BitVec.ofNat 61 (address / 8)
  have key : cell.toNat = address / 8 := Nat.mod_eq_of_lt (by omega)
  have eq := agree (.ram cell) (by simp only [MemLoc.busAddress,key]; omega)
  obtain ⟨word,found,rfl⟩ := Option.map_eq_some_iff.mp read
  have value : ramWord64? s cell.baseAddr = some word := eq.symm.trans found
  let index : Fin 8 := ⟨address % 8,Nat.mod_lt _ (by decide)⟩
  have actual := byte_of_ramWord64?_eq_some value index
  have packed (v : BitVec 64) (i : Fin 8) : (wordBytes v)[i] = v.extractLsb' (8 * i.val) 8 := by fin_cases i <;> rfl
  rw [packed,RamCell.baseAddr_toNat,key,show address / 8 * 8 + index.val = address by dsimp [index]; omega] at actual
  exact actual

/-- At an actual WRITE, successful prefix grounding gives the interpreter's literal x12 and
guest-buffer reads on the reached Sail state. Empty buffers require no data-byte occurrence. -/
theorem RealizedMemoryReplay.sail_write_buffer {w : EnsembleWitness (native image source target)} {paths : MemoryPaths}
    (replay : RealizedMemoryReplay w paths) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w)
    (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid)
    {i : Fin c.ordered.length} {d : Dispatch F} (physical : d ∈ physicalDispatches (observed w))
    (position : DispatchAt c i d) (earlier : PrefixSteps c valid i.val) :
    ∃ current bytes, c.pairedTrajectory valid i.val = some current ∧ paths.writeBytes? image source d = some bytes ∧
      current.sail.get_reg? 12 = some d.request.header.length.toBitVec64 ∧
      (HostReadContext.ofSail current.sail).readGuest? (FormalModel.Shard.policy SP1Prime image).memory
        d.request.header.address.toBitVec64.toNat d.request.header.length.toBitVec64.toNat = some bytes := by
  obtain ⟨current,atCut,all⟩ := replay.reached_prefix (native_replay_inputs w checked fit raw) c valid i.isLt.le earlier
  rw [position.1] at all
  obtain ⟨bytes,result,size,guest⟩ := replay.buffer_exists checked fit raw physical
  have x12 := replay.x12 (native_dispatch_origin w checked fit raw d physical)
  have reg := all (.reg 12) (by decide)
  obtain ⟨_,span,hs,header⟩ := (native_dispatch_headers w checked fit raw).2 d physical
  obtain ⟨addr,len,_,lo,endAddr,upper,_⟩ := hs
  rw [header] at addr len lo endAddr
  refine ⟨current,bytes,atCut,result,reg.symm.trans x12,?_⟩
  rw [Word.toBitVec64_toNat addr,Word.toBitVec64_toNat len,HostReadContext.readGuest?_eq_some_iff]
  refine ⟨lo,endAddr.symm.le.trans upper,size,?_⟩
  intro k hk
  have bound : d.request.header.address.toNat + k < 2^48 := by
    omega
  exact sail_byte all _ bound (replay.guest_byte (guest ⟨k,hk⟩))

/-- The actual complete WRITE interpreter at a reached CPU cut performs precisely the
descriptor effect on its real input host, with no guest-memory write in its output. -/
theorem RealizedMemoryReplay.sail_write_execution {w : EnsembleWitness (native image source target)} {paths : MemoryPaths}
    (replay : RealizedMemoryReplay w paths) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w)
    (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid)
    {i : Fin c.ordered.length} {d : Dispatch F} (physical : d ∈ physicalDispatches (observed w))
    (position : DispatchAt c i d) (earlier : PrefixSteps c valid i.val) :
    ∃ current bytes, c.pairedTrajectory valid i.val = some current ∧ paths.writeBytes? image source d = some bytes ∧
      ∀ effect, current.host.executeKind (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) .write
          d.request.header.descriptor.toBitVec64 d.request.header.address.toBitVec64 = some effect ↔
        ∃ after, d.route.Effect current.host bytes after ∧ effect = ⟨after,none⟩ := by
  obtain ⟨current, bytes, atCut, read, x12, buffer⟩ :=
    replay.sail_write_buffer checked fit raw c valid physical position earlier
  refine ⟨current,bytes,atCut,read,fun effect => ?_⟩
  rw [HostState.execute_write_iff,Dispatch.route]
  constructor
  · rintro ⟨n,b,next,hn,hb,paid,rfl⟩
    obtain rfl := Option.some.inj (hn.symm.trans x12)
    obtain rfl := Option.some.inj (hb.symm.trans buffer)
    exact ⟨next,(WriteRoute.effect_iff ..).mpr paid,rfl⟩
  · rintro ⟨next,paid,rfl⟩
    exact ⟨_,_,next,x12,buffer,(WriteRoute.effect_iff ..).mp paid,rfl⟩

end SP1Clean.Export.WriteObservationAssembly
