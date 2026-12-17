module

public import SP1Clean.Export.ShardCommitmentChain
public import SP1Clean.FormalModel.Contracts.StockExecutionChain

/-! # Native execution endpoints in released Core records

The native header records a fresh HALT receipt. A released Core record carries the
cumulative exit code, including on empty shards following that HALT. Both come from
the same authenticated host endpoints. PC and timestamp use the released limb orders.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine FormalModel.Shard FormalModel.StockExecutionChain
open InstalledAssembly (Context LocalStatement SP1Field)

/-- The three PC limbs in the verifying key and shard proof. -/
@[expose] def corePc (pc : BitVec 64) : SP1Word48 SP1Field :=
  let word := Semantics.bitVecToWord (p := SP1Prime) pc
  #v[word[0],word[1],word[2]]

private def coreClock (n : Nat) : SP1Timestamp SP1Field :=
  #v[(n / 2^32 % 2^16 : Nat), (n / 2^24 % 2^8 : Nat), (n / 2^16 % 2^8 : Nat), (n % 2^16 : Nat)]

private theorem clock_value (n : Nat) (bound : n < 2^48) : (coreClock n).toNat = n := by
  have limb (k : Nat) {d : Nat} (pos : 0 < d) (small : d ≤ SP1Prime) :
      ((k % d : Nat) : SP1Field).val = k % d := ZMod.val_natCast_of_lt ((Nat.mod_lt _ pos).trans_le small)
  simp [SP1Timestamp.toNat, coreClock, limb _ (by decide : 0 < 65536) (by decide),
    limb _ (by decide : 0 < 256) (by decide)]
  omega

/-- Project a complete state to the three fields checked at a Core shard cut. -/
def coreCoordinates (s : ExecutionState) : Coordinates SP1Field :=
  ⟨corePc ((s.sail.regs.get? LeanRV64D.Register.PC).getD 0), coreClock s.clock, ((s.host.exitCode.getD 0).toNat : SP1Field)⟩

/-- Read the same projection directly from a finite snapshot without constructing the Sail RAM map. -/
def snapshotCoordinates (s : ExecutionSnapshot) : Coordinates SP1Field :=
  ⟨corePc s.pc, coreClock s.clock, ((s.host.exitCode.getD 0).toNat : SP1Field)⟩

private theorem snapshotCoordinates_eq (s : ExecutionSnapshot) : snapshotCoordinates s = coreCoordinates s.realize := rfl

/-- Populate the Core execution fields on the same records used for commitment publication. -/
@[expose] def withCoordinates (base : LocalStatement → SP1PublicValues SP1Field) (s : LocalStatement) : SP1PublicValues SP1Field :=
  let src := snapshotCoordinates s.context.source
  let dst := snapshotCoordinates s.context.target
  { base s with pc_start := src.pc, initial_timestamp := src.timestamp, prev_exit_code := src.exitCode
                next_pc := dst.pc, last_timestamp := dst.timestamp, exit_code := dst.exitCode
                is_first_execution_shard := if s.context.source.clock = 1 ∧ s.context.target.clock ≠ 1 then 1 else 0 }

private theorem valid_record {s : LocalStatement} {es : List ExecutionEvent} (facts : ExecutionFacts s.context s.header es)
    (base : LocalStatement → SP1PublicValues SP1Field) :
    localValid (withExecutionBit (withCoordinates base) s) = true := by
  have timestampEq : coreClock s.context.source.clock = coreClock s.context.target.clock ↔
      s.context.source.clock = s.context.target.clock := by
    refine ⟨fun eq => ?_, congrArg coreClock⟩
    simpa only [clock_value _ facts.executes.1.2.2.1, clock_value _ facts.resources.1.2.2.2.2.1]
      using congrArg SP1Timestamp.toNat eq
  have selector : s.header.is_execution_shard = if s.context.source.clock = s.context.target.clock then 0 else 1 := by
    rw [facts.header_eq]; rfl
  have clocks : coreClock s.context.source.realize.clock = coreClock s.context.target.realize.clock ↔
      s.context.source.clock = s.context.target.clock := timestampEq
  simp only [localValid, withExecutionBit, withCoordinates, snapshotCoordinates_eq, coreCoordinates, clocks, selector]
  by_cases eq : s.context.source.clock = s.context.target.clock
  · have empty : es = [] := by
      have count := facts.count
      rw [eq, Nat.sub_self] at count
      simpa using count
    have same := ExecutionPath.nil_iff.mp (empty ▸ facts.executes.2)
    simp [eq, same]
  · have running : s.context.source.realize.host.exitCode = none := by
      apply facts.executes.2.running
      rintro rfl
      exact eq (congrArg ExecutionState.clock (ExecutionPath.nil_iff.mp facts.executes.2)).symm
    by_cases first : s.context.source.clock = 1
    · have later : s.context.target.clock ≠ 1 := fun h => eq (first.trans h.symm)
      simp [first, later, Ne.symm later, running, show s.context.source.realize.clock = 1 from first, coreClock]
    · simp [eq, first, running]

private theorem timestampHalves (s : ExecutionSnapshot) (small : s.clock < 2^48) :
    clockHalves (snapshotCoordinates s).timestamp =
      (((s.clock / 2^24 : Nat) : SP1Field), ((s.clock % 2^24 : Nat) : SP1Field)) := by
  let n := s.clock
  change n < 2^48 at small
  have hi : n / 2^24 % 2^8 + 2^8 * (n / 2^32 % 2^16) = n / 2^24 := by omega
  have lo : n % 2^16 + 2^16 * (n / 2^16 % 2^8) = n % 2^24 := by omega
  have h := congrArg (fun k : Nat => (k : SP1Field)) hi
  have l := congrArg (fun k : Nat => (k : SP1Field)) lo
  push_cast at h l
  exact Prod.ext h l

private theorem clockValues (s : ExecutionSnapshot) (small : s.clock < 2^48) :
    let t := clockHalves (snapshotCoordinates s).timestamp
    (t.1.val,t.2.val) = (s.clock/2^24,s.clock%2^24) := by
  rw [timestampHalves s small]
  have rb : 2^24 < SP1Prime := by decide
  simp only [ZMod.val_natCast_of_lt (show s.clock/2^24 < SP1Prime by omega),
    ZMod.val_natCast_of_lt (show s.clock%2^24 < SP1Prime by omega)]

private theorem clockSumNeOne (s : ExecutionSnapshot) (small : s.clock < 2^48)
    (phase : s.clock % 8 = 1) (later : 1 < s.clock) :
    let t := clockHalves (snapshotCoordinates s).timestamp
    t.1 + t.2 - 1 ≠ 0 := by
  rw [timestampHalves s small]
  change ((s.clock/2^24 : Nat) : SP1Field) + ((s.clock%2^24 : Nat) : SP1Field) - 1 ≠ 0
  have total : s.clock / 2^24 + s.clock % 2^24 < SP1Prime := by
    have : 2*2^24 < SP1Prime := by decide
    omega
  intro zero
  have one := sub_eq_zero.mp zero
  rw [← Nat.cast_add] at one
  have val := congrArg ZMod.val one
  rw [ZMod.val_natCast_of_lt total] at val
  change s.clock / 2^24 + s.clock % 2^24 = 1 at val
  omega

private theorem ticks_multiple (es : List ExecutionEvent) : (es.map ExecutionEvent.duration).sum % 8 = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [Nat.add_mod,ExecutionEvent.duration,ExecutionEvent.schedule,ordinarySchedule,syscallSchedule,ih]

/-- Every verified native execution shard supplies the timestamps and auxiliaries accepted by
the released public-values AIR, including empty shards and crossings of a 24-bit boundary. -/
theorem timestampAir_of_execution {s : LocalStatement} {es : List ExecutionEvent}
    (facts : ExecutionFacts s.context s.header es) (base : LocalStatement → SP1PublicValues SP1Field) :
    timestampAir (finalizeTimestamps (withExecutionBit (withCoordinates base) s)) = true := by
  let src := s.context.source
  let dst := s.context.target
  have left : src.clock < 2^48 := facts.executes.1.2.2.1
  have right : dst.clock < 2^48 := facts.resources.1.2.2.2.2.1
  have equal : clockHalves (snapshotCoordinates dst).timestamp = clockHalves (snapshotCoordinates src).timestamp ↔
      src.clock = dst.clock := by
    constructor
    · intro halves
      have sizes := congrArg (fun t : SP1Field × SP1Field => (t.1.val,t.2.val)) halves
      change ((_,_) : Nat × Nat) = (_,_) at sizes
      rw [clockValues dst right,clockValues src left] at sizes
      obtain ⟨hi,lo⟩ := Prod.mk.inj sizes
      omega
    · intro same
      rw [timestampHalves src left,timestampHalves dst right,same]
  have selection : s.header.is_execution_shard = if src.clock = dst.clock then 0 else 1 := by
    rw [facts.header_eq]; rfl
  apply timestampAir_finalize
  · change s.header.is_execution_shard = if clockHalves (snapshotCoordinates dst).timestamp = clockHalves (snapshotCoordinates src).timestamp then 0 else 1
    by_cases same : src.clock = dst.clock
    · simp [equal.mpr same,selection,same]
    · rw [ite_eq_right (mt equal.mp same),selection,ite_eq_right same]
  · intro executes
    change s.header.is_execution_shard = 1 at executes
    have active : es ≠ [] := by
      intro nil
      have same : src.clock = dst.clock :=
        (congrArg ExecutionState.clock (ExecutionPath.nil_iff.mp (nil ▸ facts.executes.2))).symm
      simp [selection,same] at executes
    obtain ⟨e,rest,rfl⟩ := List.exists_cons_of_ne_nil active
    have phase : src.clock % 8 = 1 := (facts.encoded 0 _ e rfl rfl).1
    have cost : dst.clock = src.clock + ((e::rest).map ExecutionEvent.duration).sum := facts.executes.2.clock
    have count := facts.count
    change 8*(e::rest).length ≤ dst.clock-src.clock at count
    exact clockSumNeOne dst right (by rw [cost,Nat.add_mod,phase,ticks_multiple])
      (by simp only [List.length_cons] at count; omega)

private theorem scan_native {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {shards : List LocalStatement} (accepted : AcceptedChain image banks source shards target)
    (base : LocalStatement → SP1PublicValues SP1Field) (seen : Bool) :
    let records := FormalModel.StockCommitmentChain.attach banks seen (shards.map (withExecutionBit (withCoordinates base)))
    scan (coreCoordinates source.realize) records = some (coreCoordinates target.realize) := by
  induction shards generalizing source seen with
  | nil =>
    exact congrArg (fun st => some (coreCoordinates st)) ((ExecutionSnapshot.equivalent_iff ..).mp accepted)
  | cons s rest ih =>
    obtain ⟨_, _, join, raw, tail⟩ := accepted
    obtain ⟨_, facts, _⟩ := Payload.soundness s.context raw
    have same := (ExecutionSnapshot.equivalent_iff ..).mp join
    simp only [List.map_cons, FormalModel.StockCommitmentChain.attach, scan]
    split
    · change scan (snapshotCoordinates s.context.target) _ = _
      rw [snapshotCoordinates_eq]
      exact ih tail _
    · rename_i bad
      apply (bad ⟨?_, valid_record facts base⟩).elim
      change snapshotCoordinates s.context.source = coreCoordinates source.realize
      rw [snapshotCoordinates_eq, same]

private theorem first_count {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {shards : List LocalStatement} (accepted : AcceptedChain image banks source shards target)
    (base : LocalStatement → SP1PublicValues SP1Field) (seen : Bool) (started : 1 ≤ source.clock) :
    let records := FormalModel.StockCommitmentChain.attach banks seen (shards.map (withExecutionBit (withCoordinates base)))
    firstCount records + (if target.clock = 1 then 1 else 0) = if source.clock = 1 then 1 else 0 := by
  induction shards generalizing source seen with
  | nil =>
    have same := congrArg ExecutionState.clock ((ExecutionSnapshot.equivalent_iff ..).mp accepted)
    change source.clock = target.clock at same
    simp [FormalModel.StockCommitmentChain.attach, firstCount, same]
  | cons s rest ih =>
    obtain ⟨_, _, join, raw, tail⟩ := accepted
    obtain ⟨_, facts, _⟩ := Payload.soundness s.context raw
    have same := congrArg ExecutionState.clock ((ExecutionSnapshot.equivalent_iff ..).mp join)
    change source.clock = s.context.source.clock at same
    have order := facts.resources.1.2.2.1
    have suffix := ih tail (seen || s.header.is_execution_shard == 1) (by omega)
    let records := FormalModel.StockCommitmentChain.attach banks (seen || s.header.is_execution_shard == 1)
      (rest.map (withExecutionBit (withCoordinates base)))
    change firstCount records + _ = _ at suffix
    have head (v : SP1PublicValues SP1Field) (vs : List (SP1PublicValues SP1Field)) :
        firstCount (v :: vs) = firstCount vs + (if v.is_first_execution_shard = 1 then 1 else 0) := by
      by_cases flag : v.is_first_execution_shard = 1 <;> simp [firstCount, flag]
    simp only [List.map_cons, FormalModel.StockCommitmentChain.attach, head]
    change firstCount records + (if (if s.context.source.clock = 1 ∧ s.context.target.clock ≠ 1 then (1 : SP1Field) else 0) = 1
      then 1 else 0) + _ = _
    rw [same]
    by_cases first : s.context.source.clock = 1 <;> by_cases last : s.context.target.clock = 1 <;>
      by_cases final : target.clock = 1 <;> simp [first, last, final] at suffix ⊢ <;> omega

/-- Every accepted native chain opens its complete execution-coordinate stream at the
actual realized endpoints, even when the first or last shard is empty. -/
theorem AcceptedChain.core_coordinates {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {shards : List LocalStatement}
    (accepted : AcceptedChain image banks source shards target) (base : LocalStatement → SP1PublicValues SP1Field) :
    scan (coreCoordinates source.realize) (coreCommitments banks shards (withCoordinates base)) =
      some (coreCoordinates target.realize) := scan_native accepted base false

/-- Check every submitted coordinate pair against its native source and target. Comparing the
two lists also checks their lengths, including duplicate identity cuts. -/
@[expose] def opensCoordinates (shards : List LocalStatement) (records : List (SP1PublicValues SP1Field)) : Bool :=
  shards.map (fun s => (snapshotCoordinates s.context.source, snapshotCoordinates s.context.target)) ==
    records.map (fun v => (incoming v, outgoing v))

private theorem opens_attach {banks : CommitmentStatement} (shards : List LocalStatement)
    (base : LocalStatement → SP1PublicValues SP1Field) (seen : Bool) :
    opensCoordinates shards
      (FormalModel.StockCommitmentChain.attach banks seen (shards.map (withExecutionBit (withCoordinates base)))) = true := by
  induction shards generalizing seen with
  | nil => rfl
  | cons s rest ih =>
    have tail := ih (seen || s.header.is_execution_shard == 1)
    simpa [opensCoordinates, FormalModel.StockCommitmentChain.attach, FormalModel.StockCommitmentChain.write,
      withExecutionBit, withCoordinates, incoming, outgoing] using tail

/-- The shared submitted field arrays must pass the Core loops and open the native endpoints.
The commitments may be published according to any schedule accepted by Core. -/
@[expose] def checkCoreOpenings (layout : SP1PublicValuesLayout) (entry : SP1Word48 SP1Field) (experimental : Bool)
    (banks : CommitmentStatement) (shards : List LocalStatement) (tapes : List (List ExecutionEvent))
    (raw : List (Array SP1Field)) : Bool :=
  (raw.mapM (SP1PublicValues.decode? layout)).any fun records =>
    opensCoordinates shards records && checkRecords entry experimental records && FormalModel.StockCommitmentChain.check banks tapes records

/-- An opening identifies both coordinates of each submitted record with that native shard's
finite snapshots. The shared decoding fixes the order, lengths and commitment stream. -/
theorem checkCoreOpenings_iff (layout : SP1PublicValuesLayout) (entry : SP1Word48 SP1Field) (experimental : Bool)
    (banks : CommitmentStatement) (shards : List LocalStatement) (tapes : List (List ExecutionEvent))
    (raw : List (Array SP1Field)) :
    checkCoreOpenings layout entry experimental banks shards tapes raw = true ↔ ∃ records,
      raw.mapM (SP1PublicValues.decode? layout) = some records ∧
      List.Forall₂ (fun (s : LocalStatement) v => snapshotCoordinates s.context.source = incoming v ∧
        snapshotCoordinates s.context.target = outgoing v) shards records ∧
      checkRecords entry experimental records = true ∧ FormalModel.StockCommitmentChain.check banks tapes records = true := by
  have opens (records : List (SP1PublicValues SP1Field)) : opensCoordinates shards records = true ↔
      List.Forall₂ (fun (s : LocalStatement) v => snapshotCoordinates s.context.source = incoming v ∧
        snapshotCoordinates s.context.target = outgoing v) shards records := by
    simp only [opensCoordinates, beq_iff_eq]
    rw [← List.forall₂_eq_eq_eq]
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, Prod.mk.injEq]
  unfold checkCoreOpenings
  cases raw.mapM (SP1PublicValues.decode? layout) <;> simp [opens, and_assoc]

/-- On a boot-to-HALT chain the Core loop reads the actual image entry and HALT sentinel.
The default configuration accepts exactly exit zero. Experimental mode carries the authentic
nonzero guest status through any subsequent empty shards. -/
theorem AcceptedChain.check_boot_coordinates {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {shards : List LocalStatement} {input : HostInputs} {exit : BitVec 32}
    (accepted : AcceptedChain image banks source shards target) (begins : source.realize = image.executionBoot input)
    (stopped : target.host.exitCode = some exit) (base : LocalStatement → SP1PublicValues SP1Field) (experimental : Bool) :
    check (corePc image.entry) experimental (coreCommitments banks shards (withCoordinates base)) =
      (experimental || exit.toNat == 0) := by
  obtain ⟨tapes, _, trace, _⟩ := accepted.soundness
  rw [begins] at trace
  have halted : target.realize.host.exitCode ≠ none := by
    change target.host.exitCode ≠ none
    simp [stopped]
  have parked := replayEvents?_terminal_pc (fun h => (h (image.executionBoot_running input)).elim) (ExecutionPath.replay trace) halted
  obtain ⟨pre, _, call, ending, _, step, zero, operand⟩ := ExecutionPath.ends_in_halt trace (image.executionBoot_running input) stopped
  have bound := step.halt_bounds zero
  have small : exit.toNat < SP1Prime := by
    rw [← operand, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound.2]
    exact bound.1
  have code : ((exit.toNat : SP1Field) = 0) ↔ exit.toNat = 0 := by
    refine ⟨fun eq => ?_, fun eq => by rw [eq, Nat.cast_zero]⟩
    simpa [ZMod.val_natCast_of_lt small] using congrArg ZMod.val eq
  have startClk : source.clock = 1 := congrArg ExecutionState.clock begins
  have later : target.clock ≠ 1 := by
    have clock := ExecutionPath.clock trace
    rw [ending, List.map_append, List.sum_append] at clock
    change target.clock = 1 + ((pre.map ExecutionEvent.duration).sum + 264) at clock
    omega
  have unique := first_count accepted base false (by omega)
  change firstCount (coreCommitments banks shards (withCoordinates base)) + _ = _ at unique
  simp [startClk, later] at unique
  have bootEq : coreCoordinates source.realize = boot (corePc image.entry) := by
    rw [begins]
    change Coordinates.mk (corePc ((image.initialSailState.regs.get? LeanRV64D.Register.PC).getD 0)) _ _ = _
    rw [image.initialSailState_pc]
    change Coordinates.mk (corePc image.entry) (coreClock 1) ((0 : Nat) : SP1Field) = boot (corePc image.entry)
    simp [coreClock, boot]
  have scanEq := accepted.core_coordinates base
  rw [bootEq] at scanEq
  have haltWord : corePc haltPc = #v[1,0,0] := by decide
  have endCode : target.realize.host.exitCode = some exit := stopped
  have exitEq : (((exit.toNat : SP1Field) == 0) = (exit.toNat == 0)) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using code
  simp [check, unique, scanEq, coreCoordinates, parked, haltWord, endCode, exitEq]

/-- For any cuts of a bounded boot execution through HALT, one set of compiled records opens
every native boundary, passes the commitment checks, and yields the released exit policy. -/
theorem compile_partition_core_execution (ctx : Context) (events : List ExecutionEvent) (cuts : List Nat)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {input : HostInputs} {exit : BitVec 32}
    (begins : ctx.source.realize = ctx.image.executionBoot input) (stopped : ctx.target.host.exitCode = some exit)
    (base : LocalStatement → SP1PublicValues SP1Field) (experimental : Bool) :
    ∃ shards, compilePartition? ctx events cuts = some shards ∧
      AcceptedChain ctx.image ctx.commitments ctx.source shards ctx.target ∧
      (sp1Machine SP1Prime ctx.image).Trace ctx.source.realize events ctx.target.realize ∧
      let records := coreCommitments ctx.commitments shards (withCoordinates base)
      List.Forall₂ CommitmentOpening shards records ∧ opensCoordinates shards records = true ∧
      FormalModel.StockCommitmentChain.check ctx.commitments (cuts.splitLengths events ++ [events.drop cuts.sum]) records = true ∧
      check (corePc ctx.image.entry) experimental records = (experimental || exit.toNat == 0) := by
  obtain ⟨shards, compiled, accepted, trace, opens, _, _, commitments⟩ :=
    compile_partition_commitments ctx events cuts run preset (withCoordinates base)
  have nonempty : events ≠ [] := by
    rintro rfl
    have same := ExecutionPath.nil_iff.mp trace
    have hostEq := congrArg (fun s : ExecutionState => s.host.exitCode) (same.trans begins)
    change ctx.target.host.exitCode = none at hostEq
    rw [stopped] at hostEq
    contradiction
  have active : !events.isEmpty = true := by cases events <;> simp_all
  exact ⟨shards, compiled, accepted, trace, opens, opens_attach shards base false, commitments.trans active,
    accepted.check_boot_coordinates begins stopped base experimental⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
