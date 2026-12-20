module

public import SP1Clean.Proofs.Completeness.SparseTape
public import SP1Clean.Proofs.Completeness.MixedCompiledRows
public import SP1Clean.Semantics.Transition.SnapshotView
import SP1Clean.Proofs.Sail.InstructionDecode

/-! # Executable chronological instruction and ECALL rows from a sparse tape

Each label computes its complete successor. Ordinary rows use the canonical decoded access planner,
chip routing and refresh-aware scheduler on the two sparse boundaries. ECALL rows use the same
incoming frontier and genuine host event as the semantic mixed compiler.
-/

public section

namespace SP1Clean.TraceGen.SparseTape
open SP1Clean.Semantics Machine LeanRV64D FormalModel.Shard ExecutionSnapshot

/-- Route one ordinary instruction or ECALL and advance its actual access timestamps. -/
@[expose] def compileRow? (program : GuestProgram) (source next : ExecutionSnapshot) (frontier : AccessFrontier) :
    ExecutionEvent → Option (MixedCompiledRow × AccessFrontier)
  | .ordinary => do
    let view ← source.sail.projectInstruction? program next.sail
    let compiled ← compileInstructionEvent? view frontier source.clock
    pure (.ordinary compiled, compiled.nextFrontier)
  | .syscall call =>
    some (.syscall frontier source.clock call, syscallFrontier frontier source.clock call)

/-- The ordered native row spine and its complete outgoing machine state and memory timestamps. -/
structure CompiledTape where
  /-- The ordinary and syscall table inputs in chronological order. -/
  rows : List MixedCompiledRow
  /-- Complete sparse state after the last event. -/
  final : ExecutionSnapshot
  /-- The latest bus timestamp for every register and RAM word. -/
  frontier : AccessFrontier

/-- Compile the chronological inputs of the 25 ordinary chips and the ECALL adapter, threading the
actual previous-access times. The result also retains the outgoing state and frontier. -/
@[expose] def compileRows? (host : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot)
    (frontier : AccessFrontier) : List ExecutionEvent → Option CompiledTape
  | [] => some ⟨[], source, frontier⟩
  | head :: tail => do
    let next ← nativeStep? host program source head
    let (row, outgoing) ← compileRow? program source next frontier head
    let rest ← compileRows? host program next outgoing tail
    pure { rest with rows := row :: rest.rows }

/-- Sparse and realized Sail snapshots compute the same canonical instruction projection. -/
theorem projectInstruction?_eq {image : ProgramImage} {valid : image.Valid} (decodable : image.Decodable)
    (source target : SailSnapshot) (cfg : SailConfigured source.realize) :
    source.projectInstruction? (image.toGuestProgram valid) target =
      projectSP1Transition? (image.toGuestProgram valid) ⟨source.realize, ⟨.ordinary, target.realize⟩⟩ := by
  let program := image.toGuestProgram valid
  let loc : LocatedTransition := ⟨source.realize, ⟨.ordinary, target.realize⟩⟩
  cases atPc : source.registers.get? Register.PC with
  | none =>
    have absent : source.realize.regs.get? Register.PC = none := atPc
    simp [SailSnapshot.projectInstruction?, projectSP1Transition?, atPc, absent]
  | some pc =>
    have first : loc.source.regs.get? Register.PC = some pc := atPc
    change source.projectInstruction? program target = projectSP1Transition? program loc
    cases fetched : program.fetchWord pc with
    | none => simp [SailSnapshot.projectInstruction?, projectSP1Transition?, atPc, first, fetched]
    | some word =>
      have listed : (pc, word) ∈ image.rom := by
        obtain ⟨r, found, contents⟩ := Option.map_eq_some_iff.mp fetched
        have addr : r.1 = pc := eq_of_beq (List.find?_some (p := fun r : BitVec 64 × BitVec 32 => r.1 == pc) found)
        exact (Prod.ext addr contents : r = (pc, word)) ▸ List.mem_of_find?_eq_some found
      obtain ⟨i, parsed⟩ := Option.isSome_iff_exists.mp (decodable _ listed)
      have official := decodeLocated?_eq_some_of (located := loc) first fetched (SailDecode.instructionDecode_agrees _ _ parsed _ cfg)
      simp only [SailSnapshot.projectInstruction?, projectSP1Transition?, atPc, first, fetched, parsed, official,
        Option.bind_eq_bind, Option.bind_some, SailSnapshot.locationValues_eq, instructionAccessPlan?]
      rfl

private theorem compile_of_route {image : ProgramImage} {valid : image.Valid} (decodable : image.Decodable)
    {host : HostPolicy} (upper : host.memory.upper = 2 ^ 48)
    (protects : ∀ address, image.readOnly address = true → host.memory.readOnly address = true)
    (source : ExecutionSnapshot) (frontier : AccessFrontier) {target : ExecutionState}
    (events : List ExecutionEvent) (rows : List MixedCompiledRow) (cfg : SailConfigured source.realize.sail)
    (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail)
    (path : ExecutionPath host (image.toGuestProgram valid) source.realize events target)
    (encoded : ExecutionPath.Encoded host (image.toGuestProgram valid) source.realize events)
    (routed : routeMixedRows? host (image.toGuestProgram valid) frontier source.realize events = some rows) :
    ∃ out last, compileRows? host (image.toGuestProgram valid) source frontier events = some ⟨rows, out, last⟩ ∧
      out.realize = target ∧ events.foldlM (mixedAccessStep host (image.toGuestProgram valid))
        (source.realize, frontier) = some (target, last) := by
  let program := image.toGuestProgram valid
  induction events generalizing source frontier rows with
  | nil =>
    cases ExecutionPath.nil_iff.mp path
    cases Option.some.inj routed
    exact ⟨source, frontier, rfl, rfl, rfl⟩
  | cons event rest ih =>
    cases path with
    | cons step path =>
      obtain ⟨head, later⟩ := (ExecutionPath.encoded_cons_iff step).mp encoded
      obtain ⟨next, first, same⟩ := nativeStep?_complete decodable upper cfg loaded step head
      subst_vars
      have frame := step.frame cfg loaded
      have nextLoaded := image.romLoaded_of_readOnly valid (fun addr h => frame.2 addr (protects addr h)) loaded
      have tail (outgoing : AccessFrontier) (remaining : List MixedCompiledRow)
          (restRoute : routeMixedRows? host program outgoing next.realize rest = some remaining) :=
        ih next outgoing remaining frame.1 nextLoaded path later restRoute
      simp only [routeMixedRows?, emitMixedAccessStep?, step.replay, Option.bind_eq_bind, Option.bind_some] at routed
      cases event with
      | ordinary =>
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at routed
        obtain ⟨view, seen, row, generated, remaining, restRoute, rfl⟩ := routed
        obtain ⟨out, last, made, finalEq, folded⟩ := tail row.nextFrontier remaining restRoute
        have found := (projectInstruction?_eq decodable source.sail next.sail cfg).trans seen
        have generatedAt : compileInstructionEvent? view frontier source.clock = some row := generated
        exact ⟨out, last, by simp [compileRows?, first, compileRow?, found, generatedAt, made], finalEq,
          by simpa only [List.foldlM_cons, mixedAccessStep, emitMixedAccessStep?, step.replay, seen, generated,
            bind, Option.bind_some] using folded⟩
      | syscall call =>
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at routed
        obtain ⟨remaining, restRoute, rfl⟩ := routed
        obtain ⟨out, last, made, finalEq, folded⟩ := tail _ remaining restRoute
        change compileRows? host _ next (syscallFrontier frontier source.clock call) rest = _ at made
        exact ⟨out, last, by simp [compileRows?, first, compileRow?, made]; rfl, finalEq,
          by simpa only [List.foldlM_cons, mixedAccessStep, emitMixedAccessStep?, step.replay,
            bind, Option.bind_some] using folded⟩

/-- On every admissible tape the finite compiler emits precisely the canonical mixed rows, returns
the full semantic endpoint, and computes its exact final access frontier. -/
theorem compileRows?_of_admissible {limits : ResourceLimits} {p : ℕ} {image : ProgramImage}
    {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (execution : AdmissibleExecution limits p image source target events) :
    ∃ rows out last, compileRows? (policy p image) image.program source AccessFrontier.initial events =
        some ⟨rows, out, last⟩ ∧
      routeMixedRows? (policy p image) image.program AccessFrontier.initial source.realize events = some rows ∧
      out.realize = target.realize ∧ mixedAccessPrefix (policy p image) image.program source.realize events events.length =
        some (target.realize, last) ∧ rows.length = events.length := by
  obtain ⟨rows, route, length⟩ := admissibleExecution_routeMixedRows execution
  have valid := execution.1.1
  have path := execution.1.2
  have encoded := execution.2.1
  rw [image.program_eq valid.1.1] at route path encoded ⊢
  obtain ⟨out, last, built, equal, folded⟩ := compile_of_route valid.1.2.1 rfl (fun _ h => h)
    source AccessFrontier.initial events rows valid.configured valid.romLoaded path encoded route
  exact ⟨rows, out, last, built, route, equal, by simpa only [mixedAccessPrefix, List.take_length] using folded, length⟩

/-- A finite retirement uses exactly the row and successor access frontier of
the original mixed compiler at the same tape position. -/
theorem compileRow?_at {limits : ResourceLimits} {p : ℕ} {image : ProgramImage}
    {source target before next : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution limits p image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy p image) image.program AccessFrontier.initial source.realize events = some rows)
    {cut : ℕ} {event : ExecutionEvent} (present : events[cut]? = some event) (frontier : AccessFrontier)
    (atCut : mixedAccessPrefix (policy p image) image.program source.realize events cut = some (before.realize,frontier))
    (stepped : replayStep? (policy p image) image.program before.realize event = some next.realize) :
    ∃ row outgoing, compileRow? image.program before next frontier event = some (row,outgoing) ∧ rows[cut]? = some row ∧
      mixedAccessPrefix (policy p image) image.program source.realize events (cut+1) = some (next.realize,outgoing) := by
  obtain ⟨_, _, _, arrived, replay, entry⟩ := routeMixedRows?_at routed present
  cases Option.some.inj (atCut.symm.trans arrived)
  cases Option.some.inj (stepped.symm.trans replay)
  obtain ⟨_, _, earlier, cutEq, _⟩ := admissibleExecution_mixedAccessPrefix run cut
  cases Option.some.inj (atCut.symm.trans cutEq)
  rw [mixedAccessPrefix_succ _ _ _ _ present,atCut,Option.bind_some]
  cases event with
  | ordinary =>
    obtain ⟨view,row,projected,compiled,located⟩ := entry
    have valid := run.1.1
    have projected' : before.sail.projectInstruction? image.program next.sail = some view := by
      have same := projectInstruction?_eq (valid := valid.1.1) valid.1.2.1 before.sail next.sail (run.1.frame_prefix earlier).1
      rw [← image.program_eq valid.1.1] at same
      exact same.trans projected
    have made : compileInstructionEvent? view frontier before.clock = some row := compiled
    refine ⟨.ordinary row,row.nextFrontier,?_,located,?_⟩
    · simp [compileRow?,projected',made]
    · simp [mixedAccessStep,emitMixedAccessStep?,stepped,projected,compiled]
  | syscall call =>
    exact ⟨.syscall frontier before.clock call,syscallFrontier frontier before.clock call,rfl,entry,by
      simp [mixedAccessStep,emitMixedAccessStep?,stepped]; rfl⟩

end SP1Clean.TraceGen.SparseTape
