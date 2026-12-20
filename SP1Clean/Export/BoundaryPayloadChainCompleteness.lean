module

public import SP1Clean.Export.BoundaryPayloadChain
public import SP1Clean.Export.NativeShardRealization
import SP1ToMathlib.ListMapMOption
import SP1Clean.Semantics.Execution.ClockDeterminacy

/-! # Constructing accepted native shard chains from exact release tapes

The compiler runs separately on each supplied piece and records its own public
input and physical heights. The global ordered tape joins the realized endpoints,
so each complete boundary may have a distinct finite representation.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine FormalModel.Shard
open InstalledAssembly (Context LocalStatement)

/-- Compile one exact event tape and retain the actual generated public input and ordered table heights. -/
@[expose] def compileLocal? (piece : Context × List ExecutionEvent) : Option LocalStatement :=
  (TraceGen.SparseTape.compileBoundary? piece.1 piece.2).map fun w => ⟨piece.1,w.publicInput,w.heights⟩

/-- Each local statement contains exactly its compiler's context, public input and heights.
The witness must also pass the independent check on the submitted tape. -/
@[expose] def Compiles (pieces : List (Context × List ExecutionEvent)) (shards : List LocalStatement) : Prop :=
  List.Forall₂ (fun (p : Context × List ExecutionEvent) (s : LocalStatement) =>
    ∃ w : EnsembleWitness (assembly p.1), TraceGen.SparseTape.compileBoundary? p.1 p.2 = some w ∧
      s = ⟨p.1, w.publicInput, w.heights⟩ ∧ checkExecution p.1 w p.2 = true) pieces shards

/-- The individual witnesses determine the entire ordered output of the local compiler. -/
theorem Compiles.mapM_eq_some {pieces : List (Context × List ExecutionEvent)}
    {shards : List LocalStatement} (made : Compiles pieces shards) :
    pieces.mapM compileLocal? = some shards := by
  apply (List.mapM_option_eq_some_iff ..).mpr
  unfold Compiles at made
  apply made.imp
  rintro piece s ⟨w, built, rfl, _⟩
  simp [compileLocal?, built]

/-- Every linked list of locally admissible release tapes compiles to raw accepted shard statements,
and their concatenation is the exact execution from the first incoming snapshot to the last outgoing snapshot. -/
theorem AdmittedChain.complete {image : ProgramImage} {commitments : CommitmentStatement}
    {source target : ExecutionSnapshot} {pieces : List (Context × List ExecutionEvent)}
    (run : AdmittedChain image commitments source pieces target)
    (preset : ∀ piece ∈ pieces, piece.1.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ shards : List LocalStatement, Compiles pieces shards ∧ AcceptedChain image commitments source shards target ∧
      (sp1Machine SP1Prime image).Trace source.realize (pieces.flatMap Prod.snd) target.realize := by
  induction pieces generalizing source with
  | nil =>
    have same := (ExecutionSnapshot.equivalent_iff source target).mp run
    exact ⟨[], List.Forall₂.nil, run, ExecutionPath.nil_iff.mpr same.symm⟩
  | cons piece tail ih =>
    obtain ⟨imageEq,banksEq,joined,release,rest⟩ := run
    obtain ⟨w, made, _, checked⟩ := Payload.complete piece.1 release (preset piece List.mem_cons_self)
    let s : LocalStatement := ⟨piece.1, w.publicInput, w.heights⟩
    obtain ⟨shards, pairs, tailAccepted, tailPath⟩ := ih rest (fun p m => preset p (List.mem_cons_of_mem _ m))
    obtain ⟨fit, ok, paid, step⟩ := (checkExecution_iff piece.1 w piece.2).mp checked
    have valid : w.Valid .logUp w.publicInput := ⟨fit, rfl, ok, paid⟩
    rw [imageEq, ← (ExecutionSnapshot.equivalent_iff ..).mp joined] at step
    exact ⟨s :: shards, List.Forall₂.cons ⟨w, made, rfl, checked⟩ pairs,
      ⟨imageEq, banksEq, joined, valid.statement, tailAccepted⟩, step.append tailPath⟩

/-- An accepted chain that checks the supplied labels on its actual compiled witnesses recovers
those same local release tapes and complete joins. This direction has no shard-preset assumption. -/
theorem Compiles.admitted {image : ProgramImage} {commitments : CommitmentStatement}
    {source target : ExecutionSnapshot} {pieces : List (Context × List ExecutionEvent)} {shards : List LocalStatement}
    (made : Compiles pieces shards) (accepted : AcceptedChain image commitments source shards target) :
    AdmittedChain image commitments source pieces target := by
  unfold Compiles at made
  induction made generalizing source with
  | nil => exact accepted
  | @cons p s _ _ entry _ ih =>
    obtain ⟨w, _, rfl, checked⟩ := entry
    obtain ⟨imageEq, banksEq, joined, _, rest⟩ := accepted
    exact ⟨imageEq, banksEq, joined, (checkExecution_sound p.1 (w := w) rfl checked).2.1, ih rest⟩

/-- In the installed per-shard capacity, linked exact release tapes are equivalent to a chain
of the corresponding constructed and raw-accepted native witnesses. -/
theorem AdmittedChain.iff_compiles {image : ProgramImage} {commitments : CommitmentStatement}
    {source target : ExecutionSnapshot} {pieces : List (Context × List ExecutionEvent)}
    (preset : ∀ piece ∈ pieces, piece.1.limits.LE InstalledAssembly.fixedProviderPreset) :
    AdmittedChain image commitments source pieces target ↔
      ∃ shards : List LocalStatement, Compiles pieces shards ∧ AcceptedChain image commitments source shards target := by
  constructor
  · intro run
    obtain ⟨shards,made,accepted,_⟩ := run.complete preset
    exact ⟨shards,made,accepted⟩
  · rintro ⟨shards,made,accepted⟩
    exact made.admitted accepted

/-- At boot and a stopped final host, the compiled pieces realize the supplied tape all the way through
its authenticated final HALT, with one immutable declaration statement across all shards. -/
theorem AdmittedChain.compile_boot_to_halt {image : ProgramImage} {commitments : CommitmentStatement}
    {input : HostInputs} {target : ExecutionSnapshot} {pieces : List (Context × List ExecutionEvent)} {exit : BitVec 32}
    (run : AdmittedChain image commitments (image.executionBootSnapshot input) pieces target)
    (preset : ∀ piece ∈ pieces, piece.1.limits.LE InstalledAssembly.fixedProviderPreset)
    (stopped : target.host.exitCode = some exit) :
    ∃ (shards : List LocalStatement) (valid : image.Valid) (before : List ExecutionEvent) (halt : CoreSyscallEvent),
      let events := pieces.flatMap Prod.snd
      Compiles pieces shards ∧ AcceptedChain image commitments (image.executionBootSnapshot input) shards target ∧
      events = before ++ [.syscall halt] ∧ halt.rawCode = 0 ∧ halt.arg1.setWidth 32 = exit ∧
      BootToHalt (policy SP1Prime image) image valid input events.length target.realize exit ∧
      (sp1Machine SP1Prime image).Trace (image.executionBoot input) events target.realize ∧ commitments.Matches events := by
  obtain ⟨shards,made,accepted,trace⟩ := run.complete preset
  rw [image.executionBootSnapshot_realize] at trace
  obtain ⟨valid,tapes,before,halt,ending,code,value,boot,other,declared,_⟩ := accepted.boot_to_halt stopped
  have same := (ExecutionPath.deterministic_of_final_clock trace other rfl).1
  rw [← same] at ending boot declared
  exact ⟨shards,valid,before,halt,made,accepted,ending,code,value,boot,trace,declared⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
