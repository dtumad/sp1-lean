module

public import BootTables.Terminals
import BootTables.Stable
public import SP1Clean.Export.BootGuards
public import BootTables.Snapshot
public import BootTables.Streams
public import BootTables.Declarations
public import BootTables.Registers
public import BootTables.Ram
import CleanArkLib.Machine
public import CleanArkLib.SlotDemand
public import SP1Clean.Export.BootChangeCheck
import SP1Clean.Export.BootChangeRegistry
public import SP1Clean.Export.BootSlotProjection
public import SP1Clean.Export.BootEditWitness
import SP1Clean.Export.NativeShardRealization
public import SP1Clean.Export.BootExecution
public import SP1Clean.FormalModel.ElfBootClaim
import SP1Clean.Export.BootRetirement
import SP1Clean.Export.BoundaryPayloadSoundness
import SP1Clean.FormalModel.ShardHeader

/-! # An exact table relation for bounded SP1 boot

There is one assignment of physical cells. In particular the public declaration flags
are constrained by the ECALL cells, without a second event tape. The opening supplies
the private boundary used to specialize the installation. The public wiring in `BootTables.Public`
eliminates this specialization from the verifier and preserves the same assignment.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootTables
open Air.Flat Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads (callsOfRows)
open NativeShard.SpatialReads.Payload
open CleanArkLib
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

/-- At a fixed installation the generic table adapter recovers a complete released
execution and its public header. The boot relation below also binds the call sequence. -/
theorem shard_iff (ctx : InstalledAssembly.Context)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (header : SP1PublicIO SP1Field) :
    (∃ hs arrays, (TableSystem.system (description ctx)).satisfies hs header () arrays) ↔
      ∃ events, header = SP1StateBoundary.ofExecution ctx.source ctx.target ctx.commitments ∧
        FormalModel.Shard.ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments
          ctx.image ctx.source ctx.target events := by
  rw [TableSystem.language_iff (description ctx) (realizes ctx preset)]
  exact exists_congr fun _ => Soundness.Shard.interpretation_iff

section Changes
open Circuit TableSystem.Slots FinalMemoryChange

variable (ctx : InstalledAssembly.Context) (caps : Vector Nat 130)
  (cells : SlotInput ctx caps SP1Field) {n : Nat} (words : Opening n SP1Field)

/-- The opening occupies the first public range of the joint input. All
physical table variables live in the second range. -/
@[expose] def WithRam (c : BootClaim) (header : SP1PublicIO SP1Field) (extra : List FixedCheck) (ram : Prop) : Prop :=
  let ens := assembly ctx
  let hs := capacities ctx caps
  let ch := (FinalMemoryChange.channel (p := SP1Prime)).toRaw
  let wires : Var (Opening n) SP1Field := varFromOffset (Opening n) 0
  let fixed := ReplaceFixed ens hs cells.toArray
    (⟨[Registers.position], Registers.Installed c caps words cells.toArray⟩ ::
     ⟨[Ram.position], ram⟩ :: extra)
  Remaining ens hs ch header cells fixed ∧
    WithExternalDemand ens hs ch (BootChangePorts.ports wires) (BootChangePorts.count words)
      (toElements (M := Opening n) words) cells

/-- Use the RAM opening solely to bind the final provider. -/
@[expose] def WithChanges (c : BootClaim) (header : SP1PublicIO SP1Field) (extra : List FixedCheck) : Prop :=
  WithRam ctx caps cells words c header extra (Ram.Installed c caps words cells.toArray)

/-- A second consumer can check the very same opening. The set of physical
positions being replaced is unchanged. -/
theorem withRam_and (c : BootClaim) (header : SP1PublicIO SP1Field) (extra : List FixedCheck) (a b : Prop) :
    WithRam ctx caps cells words c header extra (a ∧ b) ↔
      WithRam ctx caps cells words c header extra a ∧ b := by
  simp only [WithRam, Remaining, LocalWith, ReplaceFixed, List.forall_mem_cons]
  tauto

/-- The RAM substitution already checks the shared opening. The register bank
and the symbolic pulls may therefore use the same edits without another check. -/
theorem WithChanges.accepts {c : BootClaim} {header : SP1PublicIO SP1Field}
    {extra : List FixedCheck} (ok : WithChanges ctx caps cells words c header extra) :
    BootChangeCheck.Accepts c.image.memorySnapshot words := by
  obtain ⟨⟨⟨_, _, _, _, checked, _⟩, _⟩, _⟩ := ok
  apply Ram.Installed.accepts (caps := caps) (cells := cells.toArray)
  exact checked ⟨[Ram.position], Ram.Installed c caps words cells.toArray⟩
    (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The verifier pays for live edits once. No equality of the changed addresses
with an externally supplied inventory is required. -/
theorem checked_changes_iff (c : BootClaim) (header : SP1PublicIO SP1Field)
    (events : c.limits.events = ctx.limits.events)
    (source : ctx.source.sail.memorySnapshot = c.image.memorySnapshot)
    (good : BootChangeCheck.Accepts c.image.memorySnapshot words)
    (decoded : ctx.target.sail.memorySnapshot =
      c.image.memorySnapshot.applyPatch (BootChangeCheck.entries words))
    (extra : List FixedCheck) (ok : ∀ check ∈ extra, MatchesGroup (assembly ctx) (capacities ctx caps) cells.toArray check) :
    WithChanges ctx caps cells words c header extra ↔
      (TableSystem.Slots.system (assembly ctx)).satisfies (capacities ctx caps) header () cells := by
  let wires : Var (Opening n) SP1Field := varFromOffset (Opening n) 0
  let x := toElements (M := Opening n) words
  let env := Environment.fromArray x.toArray (.empty SP1Field)
  have read : eval env wires = words := by
    apply EnsembleWiring.eval_input (Q := Opening n)
    intro i hi
    change i < x.toList.length at hi
    change env.get (0 + i) = x.toList[i]
    have bound : i < x.toArray.size := by simpa using hi
    simp [env, Array.getElem?_eq_getElem bound]
  have same : BootChangePorts.Matches ctx.source.sail.memorySnapshot ctx.target.sail.memorySnapshot wires env := by
    rw [decoded, source, ← read]
    exact BootChangeCheck.matches_of_accepts (s := c.image.memorySnapshot)
      (words := wires) (env := env) (by rw [read]; exact good)
  let hdr : Var (fields (size SP1PublicIO)) SP1Field := varFromOffset (fields (size SP1PublicIO)) 0
  let native := Environment.fromArray (eval (Environment.fromArray cells.toArray (.empty SP1Field)) hdr).toArray (.empty SP1Field)
  have eq : verifierValues (assembly ctx) FinalMemoryChange.channel.toRaw cells.toArray =
      (FinalMemoryChangeBoundary.closed (p := SP1Prime) ctx.source.sail.memorySnapshot
        ctx.target.sail.memorySnapshot).operations.interactionValuesWith FinalMemoryChange.channel.toRaw native := by
    rw [verifierValues, ChannelWiring.eval_row _ _ _ (.empty SP1Field),
      Ensemble.verifier_filter_name _ _ _ (change_registered ctx), change_verifier]
  refine replace_external_iff _ _ _ _ x cells (replace_fixed_iff _ _ _ _ _ ?_) (change_registered ctx) ?_
  · intro check member
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | mem
    · exact (Registers.matches c caps ctx events words cells good decoded).covers _ _
    · exact (Ram.matches c caps ctx events words cells good decoded).covers _ _
    · exact ok _ mem
  exact ⟨(BootChangePorts.layout wires).2,
    ((congrArg BootChangePorts.count read.symm).trans (same native).1).trans (congrArg List.length eq.symm),
    fun key => ((same native).2 key).trans (congrArg (fun xs => balanceOf xs key) eq.symm)⟩

/-- The physical header suffices. Arbitrary accepted cells recover the entire
public input from the LogUp statement, even outside the compiler preset. -/
theorem physical_header_iff :
    let ens := assembly ctx
    let hs := capacities ctx caps
    let header := SlotEnsemble.header SP1PublicIO (Environment.fromArray cells.toArray (.empty SP1Field))
    (TableSystem.Slots.system ens).satisfies hs header () cells ↔
      (TableSystem.Slots.system ens).satisfies hs ctx.header () cells := by
  intro ens hs header
  constructor
  · intro ok
    obtain ⟨_, statement⟩ := statement_of_satisfies ens hs ok
    obtain ⟨_, facts, _⟩ := NativeShard.SpatialReads.Payload.soundness ctx statement
    have same : header = ctx.header := facts.header_eq
    rwa [same] at ok
  · intro ok
    have sat : TableSystem.Slots.Satisfies ens hs ctx.header cells := ok
    have same : header = ctx.header := sat.1.2.2.1
    rwa [same]

end Changes

private theorem flags_iff (c : BootClaim) (hs : List Bytes) (o : BootClaim.TargetOpening)
    (w : EnsembleWitness (assembly (context c hs (o.snapshot c))))
    (_header : w.publicInput = (context c hs (o.snapshot c)).header)
    (checked : (description (context c hs (o.snapshot c))).checkWitness w = true) :
    let cells := (w.tables[ecallPosition]'(by rw [← w.same_length, table_count]; decide)).table
    Flags c cells ↔ c.observesCalls (o.snapshot c).host (callsOfRows cells) = true := by
  exact flags_of_constraints c hs o w ((EnsembleCheck.checkWitness_iff ..).mp checked).2.1

/-- Full table equations at the opened boundaries. An endpoint may have more than
one representation. Soundness uses the restored values, so minimality is unnecessary. -/
def Satisfies (c : BootClaim) (w : PhysicalWitness c) : Prop :=
  let ctx := context c w.hints w.target
  TableSystem.Satisfies (description ctx) w.heights ctx.header w.tables ∧
    ∃ cells, w.tables[ecallPosition]? = some cells ∧ Flags c cells

/-- The public claim indexes the relation. There is no oracle input or side submission. -/
@[expose] def system : ConstraintSystem :=
  ConstraintSystem.ofRelation (S := fun _ => Unit) (W := PhysicalWitness) fun c _ w => Satisfies c w

/-- Recover the exact original cells, including the declaration flags. -/
theorem satisfies_iff (c : BootClaim) (raw : PhysicalWitness c) :
    system.satisfies c () () raw ↔
      ∃ w : EnsembleWitness (assembly (context c raw.hints raw.target)),
        w.publicInput = (context c raw.hints raw.target).header ∧
        w.tables.map Table.table = raw.tables ∧ EnsembleWiring.heights w = raw.heights ∧
        checkRows c raw.hints raw.target w = true := by
  let ctx := context c raw.hints raw.target
  change (TableSystem.system (description ctx)).satisfies raw.heights ctx.header () raw.tables ∧ _ ↔ _
  rw [TableSystem.satisfies_iff (description ctx) raw.heights ctx.header raw.tables]
  refine (raw.recover_iff (Flags c)).trans ?_
  simp only [checkRows, checkRowsOn, checkHeader, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  refine exists_congr fun w => and_congr_right fun header => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨checked, flags⟩
    exact ⟨⟨(flags_iff c raw.hints raw.endpoint w header checked).mp flags, header⟩, checked⟩
  · rintro ⟨⟨obs, _⟩, checked⟩
    exact ⟨checked, (flags_iff c raw.hints raw.endpoint w header checked).mpr obs⟩

/-- Execute the relation directly on a submitted assignment, including noncanonical
RAM patches. No interpreter trace or separately checked events are needed. -/
theorem check_iff (c : BootClaim) (raw : PhysicalWitness c) :
    raw.check = true ↔ system.satisfies c () () raw :=
  raw.check_iff.trans (satisfies_iff ..).symm

/-- Honest compilation preserves the exact private suffix and needs no auxiliary assignment. -/
theorem compiled {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (made : compileOpened? c hs = some w) :
    w.physical.hints = hs ∧ system.satisfies c () () w.physical :=
  ⟨(compileOpened?_source made).1, (satisfies_iff ..).mpr (w.physical.accepted_iff.mp (physical_accepted made)).2⟩

/-- Soundness and completeness preserve the private hint suffix. -/
theorem executes_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    c.Executes hs ↔ ∃ w : PhysicalWitness c, w.hints = hs ∧ system.satisfies c () () w := by
  constructor
  · intro run
    obtain ⟨w, made⟩ := Option.isSome_iff_exists.mp ((compileOpened?_isSome_iff c budget hs).mpr run)
    exact ⟨w.physical, compiled made⟩
  · rintro ⟨w, rfl, accepted⟩
    obtain ⟨_, _, _, _, checked⟩ := (satisfies_iff ..).mp accepted
    exact checkRows_sound checked

theorem language_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w, system.satisfies c () () w := by
  simp only [BootClaim.Language, executes_iff c budget]
  exact ⟨fun ⟨_, w, _, ok⟩ => ⟨w, ok⟩, fun ⟨w, ok⟩ => ⟨_, w, rfl, ok⟩⟩

-- Prove the identity on the underlying array. Comparing the two length
-- indices by reduction would unfold the complete native installation.
theorem fields_eq {c : BootClaim} {caps : Vector Nat 130} (v : SlotWitness c caps) :
    v.installed.toArray = v.cells.toArray := by
  obtain ⟨_, _, ⟨xs, _⟩⟩ := v
  exact Eq.refl xs

/-- Public row capacities with the current, still privately specialized, boot
installation. All local equations and channel polynomials share one field vector.
There is no second submission for a residual native checker. -/
@[expose] def SlotSatisfies (c : BootClaim) (caps : Vector Nat 130) (w : SlotWitness c caps) : Prop :=
  let ctx := context c w.hints w.target
  let ens := assembly ctx
  let hs := capacities ctx caps
  (TableSystem.Slots.system ens).satisfies hs ctx.header () w.installed ∧
    Declarations.Installed c caps w.cells.toArray

/-- The index fixes the claim and all 130 row capacities. The endpoint and
hint suffix in the witness still determine the native provider constants. -/
@[expose] def slotSystem : ConstraintSystem :=
  ConstraintSystem.ofRelation (Idx := BootClaim × Vector Nat 130) (S := fun _ => Unit)
    (W := fun i => SlotWitness i.1 i.2) fun i _ => SlotSatisfies i.1 i.2

/-- A direct executable checker for the exact polynomial relation. This holds
for arbitrary submitted cells, including malformed masks and changed headers. -/
theorem slot_check_iff (c : BootClaim) (caps : Vector Nat 130)
    (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size) (w : SlotWitness c caps) :
    w.check = true ↔ slotSystem.satisfies (c, caps) () () w := by
  let ctx := context c w.hints w.target
  let hs := capacities ctx caps
  have bounds : ∀ n ∈ hs.toList, n ≤ UInt64.size := by
    simpa only [hs, capacities, Vector.toList_cast] using bounded
  have eqv := TableSystem.Slots.satisfies_iff (assembly ctx) hs (lookupFree ctx) bounds ctx.header w.installed
  refine (w.check_iff (Flags c) (flags_iff c w.hints w.endpoint)).trans
    (and_assoc.symm.trans ((and_congr eqv.symm Iff.rfl).trans ?_))
  exact and_congr_right fun ok => (Declarations.installed_iff c caps ctx rfl w.installed ok).symm.trans
    (iff_of_eq (congrArg (Declarations.Installed c caps) (fields_eq w)))

/-- Successful packing gives the exact suffix and an accepted assignment, with
no payment for vacant rows. The public budget may be tailored to one program. -/
theorem compiled_slots {c : BootClaim} {caps : Vector Nat 130} {hs : List Bytes}
    {w : OpenedWitness c} (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    (built : compileOpened? c hs = some w)
    (fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) caps)) :
    (w.toSlots caps fit).hints = hs ∧ slotSystem.satisfies (c, caps) () () (w.toSlots caps fit) := by
  obtain ⟨minimal, valid⟩ := compileOpened?_accepted built
  have ok := (w.toSlots_iff caps fit).mpr ⟨minimal, w.native.checkRows_of_check valid⟩
  exact ⟨(compileOpened?_source built).1,
    (slot_check_iff c caps bounded _).mp ((w.toSlots caps fit).accepted_iff.mp ok).2⟩

/-- The layout checks exactly the prefix and header that projection drops.
The index bound is public and is checked even for an adversarial assignment. -/
theorem slot_satisfies_iff (c : BootClaim) (caps : Vector Nat 130) (w : SlotWitness c caps) :
    slotSystem.satisfies (c, caps) () () w ↔ (∀ n ∈ caps.toList, n ≤ UInt64.size) ∧
      w.Frame ∧ system.satisfies c () () w.physical := by
  constructor
  · intro accepted
    have slot : SlotSatisfies c caps w := accepted
    have bound := slot.1.1.2.1
    have bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size := by
      simpa only [capacities, Vector.toList_cast] using bound
    have ok := (slot_check_iff c caps bounded w).mpr accepted
    obtain ⟨frame, raw⟩ := w.check_iff_physical.mp ok
    exact ⟨bounded, frame, (check_iff c w.physical).mp raw⟩
  · rintro ⟨bounded, frame, raw⟩
    exact (slot_check_iff c caps bounded w).mp
      (w.check_iff_physical.mpr ⟨frame, (check_iff c w.physical).mpr raw⟩)

/-- Forget the padding without recomputing the trace or changing the private
suffix, endpoint or a single occupied field. -/
def forgetSlots : ConstraintSystem.Hom slotSystem system where
  index i := i.1
  stmt _ _ := ()
  oStmt _ _ _ := ()
  wit _ _ _ := SlotWitness.physical
  preserves i _ _ w ok := ((slot_satisfies_iff i.1 i.2 w).mp ok).2.2

/-- At the ELF interface the public loader determines the type of the private data.
An invalid ELF has no assignment, even with arbitrary private hints. -/
@[expose] def Assignment : Option BootClaim → Type
  | none => PEmpty
  | some c => PhysicalWitness c

/-- Evaluate the table relation at the public decoding. -/
@[expose] def accepts : (b : Option BootClaim) → Assignment b → Prop
  | none, _ => False
  | some c, w => Satisfies c w

/-- The ELF file, public inputs, limits, exit code, output and commitments index
the constraint system. No parsed image has to be sent with the assignment. -/
@[expose] def elfSystem : ConstraintSystem :=
  ConstraintSystem.ofRelation (Idx := ElfBootClaim) (S := fun _ => Unit)
    (W := fun c => Assignment c.resolve?) fun c _ => accepts c.resolve?

/-- Project the private input suffix from the assignment. -/
@[expose] def suffix : (b : Option BootClaim) → Assignment b → List Bytes
  | none, w => PEmpty.elim w
  | some _, w => w.hints

/-- Execute the checker at the public decoding. A malformed ELF has no assignment. -/
@[expose] def checkAssignment : (b : Option BootClaim) → Assignment b → Bool
  | none, w => PEmpty.elim w
  | some _, w => w.check

theorem checkAssignment_iff (c : ElfBootClaim) (w : Assignment c.resolve?) :
    checkAssignment c.resolve? w = true ↔ elfSystem.satisfies c () () w := by
  change _ ↔ accepts c.resolve? w
  generalize c.resolve? = b at *
  cases b with
  | none => cases w
  | some c => exact check_iff c w

/-- Produce the raw cells at the public decoding. -/
@[expose] def compileAssignment? (hs : List Bytes) : (b : Option BootClaim) → Option (Assignment b)
  | none => none
  | some c => (compileOpened? c hs).map OpenedWitness.physical

/-- The original bounded Sail/PolyFun execution relation as an ArkLib problem. -/
@[expose] def execution : ConstraintSystem :=
  ConstraintSystem.ofRelation (Idx := ElfBootClaim) (S := fun _ => Unit)
    (W := fun _ => List Bytes) fun c _ => c.Executes

private theorem accepted_execution (c : ElfBootClaim) (b : Option BootClaim) (decoded : c.resolve? = b)
    (w : Assignment b) (ok : accepts b w) : c.Executes (suffix b w) := by
  cases b with
  | none => cases w
  | some b =>
    obtain ⟨_, _, _, _, checked⟩ := (satisfies_iff b w).mp ok
    obtain ⟨image, loaded, rfl⟩ := Option.map_eq_some_iff.mp decoded
    exact ⟨image, loaded, checkRows_sound checked⟩

/-- A satisfying assignment always recovers a private suffix executing this very
file. This direction needs no capacity preset or auxiliary witness. -/
@[expose] def extract : ConstraintSystem.Hom elfSystem execution where
  index c := c
  stmt _ _ := ()
  oStmt _ _ _ := ()
  wit c _ _ := suffix c.resolve?
  preserves c _ _ := by exact accepted_execution c _ rfl

/-- The ELF assignment generator succeeds exactly on executing suffixes. -/
theorem compileAssignment?_isSome_iff (c : ElfBootClaim)
    (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) (hs : List Bytes) :
    (compileAssignment? hs c.resolve?).isSome = true ↔ c.Executes hs := by
  unfold ElfBootClaim.resolve? ElfBootClaim.Executes
  cases Elf.supervisor? c.file with
  | none => simp [compileAssignment?]
  | some image =>
    refine Iff.trans ?_ ((compileOpened?_isSome_iff (c.withImage image) budget hs).trans ?_)
    · change ((compileOpened? (c.withImage image) hs).map OpenedWitness.physical).isSome = true ↔ _
      cases compileOpened? (c.withImage image) hs <;> rfl
    · exact ⟨fun ok => ⟨_, rfl, ok⟩, fun ⟨_, h, ok⟩ => Option.some.inj h ▸ ok⟩

theorem compileAssignment?_accepted (c : ElfBootClaim) (hs : List Bytes) (w : Assignment c.resolve?)
    (made : compileAssignment? hs c.resolve? = some w) :
    extract.wit c () () w = hs ∧ elfSystem.satisfies c () () w := by
  change suffix c.resolve? w = hs ∧ accepts c.resolve? w
  generalize c.resolve? = b at *
  cases b with
  | none => cases w
  | some b =>
    obtain ⟨opened, built, rfl⟩ := Option.map_eq_some_iff.mp made
    exact compiled built

/-- At each *particular* hint suffix, satisfiability is complete as well as sound.
The statement includes the loader failure case. -/
theorem elf_executes_iff (c : ElfBootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    c.Executes hs ↔ ∃ w, extract.wit c () () w = hs ∧ elfSystem.satisfies c () () w := by
  constructor
  · intro run
    obtain ⟨w, made⟩ := Option.isSome_iff_exists.mp ((compileAssignment?_isSome_iff c budget hs).mpr run)
    exact ⟨w, compileAssignment?_accepted c hs w made⟩
  · rintro ⟨w, rfl, ok⟩
    exact extract.preserves c () () w ok

/-- Exact language equality with the single ArkLib relation indexed by ELF bytes. -/
theorem elf_satisfiable_iff (c : ElfBootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w, elfSystem.satisfies c () () w := by
  simp only [ElfBootClaim.Language, elf_executes_iff c budget]
  exact ⟨fun ⟨_, w, _, ok⟩ => ⟨w, ok⟩, fun ⟨w, ok⟩ => ⟨_, w, rfl, ok⟩⟩

namespace Packed

/-- A public policy may inspect the loaded image and public limits. -/
abbrev Policy := BootClaim → BootExecution.Layout

variable (layout : Policy)

private def providers (c : BootClaim) (w : EditWitness c (layout c)) (cells : Array SP1Field) :
    List TableSystem.Slots.FixedCheck :=
  HintNodes.checks c (layout c).tables w.advice.source cells ++
    (HintWords.checks c (layout c).tables w.advice.source cells ++
      (Snapshot.checks c (layout c).tables w.advice.target cells ++
        Streams.checks c (layout c).tables w.advice cells))

private theorem providers_cover (c : BootClaim) (w : EditWitness c (layout c)) (good : w.Controls) :
    let ctx := context c w.packed.hints w.packed.target
    ∀ check ∈ providers layout c w w.packed.installed.toArray,
      TableSystem.Slots.MatchesGroup (assembly ctx) (capacities ctx (layout c).tables)
        w.packed.installed.toArray check := by
  intro ctx check member
  rcases List.mem_append.mp member with h | h
  · exact HintNodes.covers w good ctx rfl rfl w.packed.installed check h
  rcases List.mem_append.mp h with h | h
  · exact HintWords.covers w good check h
  rcases List.mem_append.mp h with h | h
  · exact Snapshot.covers w good check h
  · exact Streams.covers w good check h

/-- Only one vector of memory edits enters the assignment. All register and
RAM observations use that vector, including the symbolic change pulls. -/
def Satisfies (c : BootClaim) (w : EditWitness c (layout c)) : Prop :=
  let v := w.packed
  let ctx := context c v.hints v.target
  let header := SlotEnsemble.header SP1PublicIO
    (Environment.fromArray w.cells.toArray (.empty SP1Field))
  Controls w ∧ WithChanges ctx (layout c).tables v.installed w.edits c header
    (providers layout c w v.installed.toArray) ∧
    Declarations.Installed c (layout c).tables w.cells.toArray

/-- The full relation with symbolic change pulls and a decoded target projects
to the same padded table assignment, even for a malicious submission. -/
theorem satisfies_iff (c : BootClaim) (w : EditWitness c (layout c)) :
    Satisfies layout c w ↔ w.Valid ∧ slotSystem.satisfies (c, (layout c).tables) () () w.packed := by
  let v := w.packed
  let ctx := context c v.hints v.target
  let header := SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field))
  suffices replace : Satisfies layout c w ↔ w.Valid ∧
      WithChanges ctx (layout c).tables v.installed w.edits c header
        (providers layout c w v.installed.toArray) ∧
        Declarations.Installed c (layout c).tables w.cells.toArray by
    refine replace.trans (and_congr_right fun good => and_congr ?_ Iff.rfl)
    have src : ctx.source.sail.memorySnapshot = c.image.memorySnapshot := source_memory c v.hints
    refine (checked_changes_iff ctx (layout c).tables v.installed w.edits c _ rfl src good.1
      (w.memory good) _ (providers_cover layout c w good.2)).trans ?_
    have same : v.installed.toArray = w.cells.toArray := fields_eq v
    rw [show header = SlotEnsemble.header SP1PublicIO
        (Environment.fromArray v.installed.toArray (.empty SP1Field)) by rw [same]]
    exact physical_header_iff ctx (layout c).tables v.installed
  constructor
  · rintro ⟨controls, changes, decls⟩
    exact ⟨⟨WithChanges.accepts _ _ _ _ changes, (controls_iff w).mp controls⟩, changes, decls⟩
  · rintro ⟨good, rest⟩
    exact ⟨(controls_iff w).mpr good.2, rest⟩

/-- Public occurrence and address bounds for the queue and WRITE providers. The checks depend only on the boot claim and the chosen layout. -/
@[expose] def InRange (c : BootClaim) (l : Layout) : Prop :=
  Gadgets.ByteChunks.cost c.publicInputs.hints + l.advice.queue + l.tables[87] < SP1Prime ∧
    BootStreamRows.publicCost c l.advice < 2^48

/-- Every boot has to reach HALT. The semantic clock argument and both
boundary contracts hold for arbitrary accepting physical submissions. -/
theorem boundary_of_satisfies (c : BootClaim) (w : EditWitness c (layout c))
    (ok : Satisfies layout c w) : BootGuards.Valid w := by
  have slots := ((satisfies_iff layout c w).mp ok).2
  have phys := ((slot_satisfies_iff c _ _).mp slots).2.2
  obtain ⟨rows, _, _, _, checked⟩ := (BootTables.satisfies_iff c _).mp phys
  obtain ⟨events, valid⟩ := (checkRows_iff ..).mp checked
  have run := ((Witness.mk w.hints events w.packed.target rows).execution_of_check valid).1.1.1
  have frame := ((slot_satisfies_iff c _ _).mp slots).2.1
  have header := frame.1
  rw [fields_eq w.packed] at header
  exact ⟨BootRetirement.clock_of_checkRows checked, header.trans w.header_eq,
    run.checkStatic, (ResourceBoundary.checkBounds_iff ..).mpr run.boundaryBounds⟩

/-- An accepting physical submission recovers the header and both original
boundary budgets without assuming any relationship to the compiler. -/
theorem endpoints_of_satisfies (c : BootClaim) (w : EditWitness c (layout c))
    (ok : Satisfies layout c w) :
    SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field)) = bootHeader c w.cells.toArray ∧
      (c.boot w.hints).resources.Fits c.limits ∧ w.packed.target.resources.Fits c.limits := by
  have valid := boundary_of_satisfies layout c w ok
  have bounds := (ResourceBoundary.checkBounds_iff ..).mp valid.2.2.2
  exact ⟨valid.2.1, bounds.1, bounds.2.1⟩

/-- Even an arbitrary accepting assignment forces the public checks
to fit. There is no need to assume a representable hint tape, a small set of
public replies, a particular endpoint or honest compilation. -/
theorem inRange_of_satisfies (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c)
    (w : EditWitness c (layout c)) (ok : Satisfies layout c w) :
    InRange c (layout c) := by
  obtain ⟨_, incoming, outgoing⟩ := endpoints_of_satisfies layout c w ok
  have limit : c.limits.boundaryBytes < SP1Prime :=
    Nat.lt_of_le_of_lt preset.2.2.2.2.2.2.2.2.2.1 (by decide)
  constructor
  · have full : Gadgets.ByteChunks.cost (c.publicInputs.hints ++ w.hints) ≤ c.limits.boundaryBytes :=
      queue_cost_le incoming
    have total := safe.2.2.1
    simp only [Gadgets.ByteChunks.cost, List.length_append, List.map_append, List.sum_append] at full ⊢
    omega
  · exact BootStreamRows.publicCost_lt c (layout c).advice w.hints w.endpoint haltPc
      (endpointClock w.cells.toArray) (BootChangeCheck.entries w.edits)
      (safe.2.1.trans_lt limit)
      ((host_cost_le incoming).trans_lt limit) ((host_cost_le outgoing).trans_lt limit)

/-- Every fixed queue and stream bank at a safe layout. -/
@[expose] def sharedProviders (c : BootClaim) (w : EditWitness c (layout c)) (cells : Array SP1Field) :
    List TableSystem.Slots.FixedCheck :=
  let caps := (layout c).tables
  [⟨[HintNodes.position, HintNodes.suffixPosition],
    HintNodes.Installed c caps w.advice.source cells (HintNodes.suffix c caps cells)⟩,
   ⟨[HintWords.position], HintWords.Installed c caps w.advice.source cells⟩,
   ⟨[Snapshot.position], Snapshot.Installed c caps w.advice.target cells⟩,
   ⟨[Streams.position], Streams.Installed c caps w.advice cells⟩,
   ⟨[Streams.blockPosition], Streams.Blocks c caps w.advice cells⟩]

/-- The relation can reject an oversized public claim immediately.
On every other claim it installs the queue and WRITE substitutions unconditionally. -/
theorem providers_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c)
    (w : EditWitness c (layout c)) :
    Satisfies layout c w ↔
      let ctx := context c w.hints w.packed.target
      let cells := w.packed.installed.toArray
      let caps := (layout c).tables
      let header := SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field))
      InRange c (layout c) ∧ Controls w ∧ WithChanges ctx caps w.packed.installed w.edits c header
        (sharedProviders layout c w cells) ∧
        Declarations.Installed c caps w.cells.toArray := by
  refine (iff_and_self.mpr (inRange_of_satisfies layout c preset safe w)).trans ?_
  apply and_congr_right
  intro range
  have bound : (layout c).tables[110] ≤ 2^27 := safe.2.2.2.2.1
  have address : Gadgets.ByteChunks.cost c.publicInputs.hints + (layout c).advice.queue < 2^48 :=
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) range.1).trans (by decide)
  simp only [Satisfies, providers, HintNodes.checks, HintWords.checks, Snapshot.checks, Streams.checks,
    ite_eq_left safe.2.2.2.1, ite_eq_left bound,
    ite_eq_left address, ite_eq_left range.1, ite_eq_left range.2, List.cons_append, List.nil_append]
  rfl

/-- The public control and provider checks share all their auxiliary inputs
with the three terminal rows. The remaining row and verifier operations are
still those of the native installation at the opened context. -/
@[expose] def WithTerminals (c : BootClaim) (w : EditWitness c (layout c))
    (q : BootQueueSeal.Counters SP1Field) (z : BootPayload.Measurements SP1Field) : Prop :=
  let ctx := context c w.hints w.packed.target
  let cells := w.packed.installed.toArray
  let caps := (layout c).tables
  let header := SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field))
  InRange c (layout c) ∧ Controls w ∧ Terminals.Clock w.cells.toArray ∧ Terminals.Queues c w q ∧
    WithRam ctx caps w.packed.installed w.edits c header (sharedProviders layout c w cells)
      (Terminals.Charged c (layout c) w cells z) ∧
    Declarations.Installed c caps w.cells.toArray

/-- Exact at every assignment. The WRITE cursor uses the checked header and
the other two terminal tuples are forced by the shared counters and bytes. -/
theorem withTerminals_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c)
    (w : EditWitness c (layout c)) (q : BootQueueSeal.Counters SP1Field) (z : BootPayload.Measurements SP1Field) :
    WithTerminals layout c w q z ↔
      Satisfies layout c w ∧
      q = BootQueueSeal.encode c (c.boot w.hints).host.io.hints w.packed.target.host.io.hints ∧
      BootPayload.Measured c.limits.boundaryBytes
        ((c.boot w.hints).resources .boundaryBytes) (w.packed.target.resources .boundaryBytes) z ∧
      Terminals.cursor c w = WriteEffects.finalCursor w.packed.target.clock
        (.fromEndpoints (c.boot w.hints).host w.packed.target.host) := by
  have small : c.limits.boundaryBytes ≤ 2^29+124 := preset.2.2.2.2.2.2.2.2.2.1
  have alloc : c.limits.allocatedHints < SP1Prime :=
    Nat.lt_of_le_of_lt preset.2.2.2.2.1 (by decide)
  have replace (range : InRange c (layout c)) (valid : w.Controls) :
      Terminals.Queues c w q ↔
        q = BootQueueSeal.encode c (c.boot w.hints).host.io.hints w.packed.target.host.io.hints :=
    Terminals.queues_iff w valid (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) range.1) alloc q
  have charge (valid : w.Controls) :=
    Terminals.charged_iff w w.packed.installed.toArray valid small
      safe.1 safe.2.1 z
  constructor
  · rintro ⟨range, controls, clock, counters, installed, decls⟩
    have valid := (controls_iff w).mp controls
    erw [propext (charge valid), withRam_and] at installed
    exact ⟨(providers_iff layout c preset safe w).mpr ⟨range, controls, installed.1, decls⟩,
      (replace range valid).mp counters, installed.2, Terminals.cursor_eq w valid clock⟩
  · rintro ⟨ok, counters, measured, _⟩
    obtain ⟨range, controls, installed, decls⟩ := (providers_iff layout c preset safe w).mp ok
    have valid := (controls_iff w).mp controls
    have clock := Terminals.clock_of_header w (endpoints_of_satisfies layout c w ok).1
    refine ⟨range, controls, clock, (replace range valid).mpr counters, ?_, decls⟩
    erw [propext (charge valid), withRam_and]
    exact ⟨installed, measured⟩

/-- No additional premise on the execution or the assignment. In particular
the payload and queue limits follow from the native acceptance proof. -/
theorem terminals_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c)
    (w : EditWitness c (layout c)) :
    Satisfies layout c w ↔ ∃ q z, WithTerminals layout c w q z := by
  constructor
  · intro ok
    obtain ⟨header, before, after⟩ := endpoints_of_satisfies layout c w ok
    have controls := ((satisfies_iff layout c w).mp ok).1.2
    have wide : c.limits.boundaryBytes < 2^48 :=
      Nat.lt_of_le_of_lt preset.2.2.2.2.2.2.2.2.2.1 (by decide)
    have a : (c.boot w.hints).resources .boundaryBytes ≤ c.limits.boundaryBytes := before .boundaryBytes
    have b : w.packed.target.resources .boundaryBytes ≤ c.limits.boundaryBytes := after .boundaryBytes
    refine ⟨_, _, (withTerminals_iff layout c preset safe w _ _).mpr ⟨ok, rfl,
      ⟨⟨a.trans_lt wide, b.trans_lt wide, a, b⟩, rfl⟩, ?_⟩⟩
    exact Terminals.cursor_eq w controls (Terminals.clock_of_header w header)
  · rintro ⟨q, z, valid⟩
    exact ((withTerminals_iff layout c preset safe w q z).mp valid).1

/-- Every accepting assignment already passes the public header and
guard equations. All their adder witnesses are local to the gates. -/
theorem withTerminals_guards (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c)
    (w : EditWitness c (layout c)) {q : BootQueueSeal.Counters SP1Field} {z : BootPayload.Measurements SP1Field}
    (ok : WithTerminals layout c w q z) :
    BootGuards.Checked HintNodes.add c w.advice (BootGuards.header w) := by
  obtain ⟨accepted, _, measured, _⟩ := (withTerminals_iff layout c preset safe w q z).mp ok
  have small : c.limits.boundaryBytes < SP1Prime :=
    Nat.lt_of_le_of_lt preset.2.2.2.2.2.2.2.2.2.1 (by decide)
  rw [HintNodes.add_eq]
  exact (BootGuards.checked_iff w ((controls_iff w).mp ok.2.1)
    ((Terminals.clock_iff _).mp ok.2.2.1) small measured).mpr (boundary_of_satisfies layout c w accepted)

/-- The six public verifier names and the complete list of endpoint
arguments specialize to the native operations at the checked assignment.
The final-memory ports have their own padded substitution. -/
theorem withTerminals_verifier (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c)
    (w : EditWitness c (layout c)) {q : BootQueueSeal.Counters SP1Field} {z : BootPayload.Measurements SP1Field}
    (ok : WithTerminals layout c w q z) :
    (assembly (context c w.hints w.packed.target)).verifierOperations.interactions =
      BootVerifier.interactions c (BootGuards.values c w.advice (BootGuards.header w) q)
        (BootVerifier.changes c w.packed.target) := by
  obtain ⟨accepted, queues, _⟩ := (withTerminals_iff layout c preset safe w q z).mp ok
  rw [BootVerifier.interactions_eq, BootGuards.values_eq w ((controls_iff w).mp ok.2.1)
    (boundary_of_satisfies layout c w accepted) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok.1.1) ok.1.2 queues]

/-- An invalid file has no assignment. -/
@[expose] def Assignment : Option BootClaim → Type
  | none => PEmpty
  | some c => EditWitness c (layout c)

/-- Read the raw submission directly from the checked edits and occupied rows. -/
@[expose] def project : (b : Option BootClaim) → Assignment layout b → BootTables.Assignment b
  | none, w => PEmpty.elim w
  | some _, w => w.packed.physical

/-- Use the fixed-capacity equations at the decoded boot claim. -/
@[expose] def accepts : (b : Option BootClaim) → Assignment layout b → Prop
  | none, _ => False
  | some c, w => Satisfies layout c w

/-- Public capacities at the ELF interface. Other provider constants inside
the table relation still use the private boundary opening. -/
@[expose] def system : ConstraintSystem :=
  ConstraintSystem.ofRelation (Idx := ElfBootClaim) (S := fun _ => Unit)
    (W := fun c => Assignment layout c.resolve?) fun c _ => accepts layout c.resolve?

private theorem preserves (b : Option BootClaim) (w : Assignment layout b) (ok : accepts layout b w) :
    BootTables.accepts b (project layout b w) := by
  cases b with
  | none => cases w
  | some c =>
    have valid := ((satisfies_iff layout c w).mp ok).2
    exact forgetSlots.preserves (c, (layout c).tables) () () _ valid

/-- Project a single opening, including the original private hints and the
actual occupied cells. No second assignment or interpreter run is required. -/
@[expose] def forget : ConstraintSystem.Hom (system layout) elfSystem where
  index c := c
  stmt _ _ := ()
  oStmt _ _ _ := ()
  wit c _ _ := project layout c.resolve?
  preserves c _ _ := by exact preserves layout c.resolve?

/-- The extractor is sound for every capacity choice and every submission. -/
@[expose] def extract : ConstraintSystem.Hom (system layout) execution :=
  BootTables.extract.comp (forget layout)

/-- Reject overlarge public capacities even for empty tables. -/
@[expose] def check : (b : Option BootClaim) → Assignment layout b → Bool
  | none, w => PEmpty.elim w
  | some c, w => decide (∀ n ∈ (layout c).tables.toList, n ≤ UInt64.size) && w.check

theorem check_iff (c : ElfBootClaim) (w : Assignment layout c.resolve?) :
    check layout c.resolve? w = true ↔ (system layout).satisfies c () () w := by
  change _ ↔ accepts layout c.resolve? w
  generalize c.resolve? = b at *
  cases b with
  | none => cases w
  | some c =>
    let v : EditWitness c (layout c) := w
    refine Iff.trans ?_ (satisfies_iff layout c v).symm
    change (_ && v.check) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, v.check_iff, slot_satisfies_iff, SlotWitness.check_iff_physical,
      BootTables.check_iff, and_left_comm]

/-- Pack the generated tables and edits at the same public decoding. -/
@[expose] def compile? (hs : List Bytes) : (b : Option BootClaim) → Option (Assignment layout b)
  | none => none
  | some c => if ∀ n ∈ (layout c).tables.toList, n ≤ UInt64.size then compileEdits? c (layout c) hs else none

private theorem compiled_at (c : BootClaim) {hs : List Bytes} {w : EditWitness c (layout c)}
    (bounded : ∀ n ∈ (layout c).tables.toList, n ≤ UInt64.size)
    (made : compileEdits? c (layout c) hs = some w) :
    w.hints = hs ∧ Satisfies layout c w := by
  obtain ⟨valid, packed⟩ := compileEdits?_source made
  obtain ⟨suffix, accepted⟩ := compileSlots?_accepted packed
  exact ⟨suffix, (satisfies_iff layout c w).mpr ⟨valid, (slot_check_iff c _ bounded _).mp
    ((SlotWitness.accepted_iff _).mp accepted).2⟩⟩

theorem compiled (c : ElfBootClaim) (hs : List Bytes) (w : Assignment layout c.resolve?)
    (made : compile? layout hs c.resolve? = some w) :
    (extract layout).wit c () () w = hs ∧ (system layout).satisfies c () () w := by
  change suffix c.resolve? (project layout c.resolve? w) = hs ∧ accepts layout c.resolve? w
  generalize c.resolve? = b at *
  cases b with
  | none => cases w
  | some c =>
    change (if ∀ n ∈ (layout c).tables.toList, n ≤ UInt64.size then compileEdits? c (layout c) hs else none) =
      some (w : EditWitness c (layout c)) at made
    by_cases bounded : ∀ n ∈ (layout c).tables.toList, n ≤ UInt64.size
    · rw [ite_eq_left bounded] at made
      exact compiled_at layout c bounded made
    · rw [ite_eq_right bounded] at made
      contradiction

/-- The release policy works at the full original preset without assuming
a successful packing or a particular choice of the private boundary. -/
theorem compile?_release_iff (c : ElfBootClaim)
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (hs : List Bytes) :
    (compile? releaseLayout hs c.resolve?).isSome = true ↔ c.Executes hs := by
  rw [← compileAssignment?_isSome_iff c preset hs]
  unfold ElfBootClaim.resolve?
  cases Elf.supervisor? c.file with
  | none => rfl
  | some image =>
    let b := c.withImage image
    change (if ∀ n ∈ (releaseSlotBudget b).toList, n ≤ UInt64.size then
      compileEdits? b (releaseLayout b) hs else none).isSome = true ↔
      ((compileOpened? b hs).map OpenedWitness.physical).isSome = true
    rw [ite_eq_left (releaseSlotBudget_bounded b), Option.isSome_map,
      compileEdits?_release_iff b preset, compileOpened?_isSome_iff b preset]

/-- Exactness holds separately for each suffix, including the rejection of
malformed files. The public policy depends only on the decoded claim. -/
theorem elf_executes_iff (c : ElfBootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    c.Executes hs ↔ ∃ w, (extract releaseLayout).wit c () () w = hs ∧
      (system releaseLayout).satisfies c () () w := by
  constructor
  · intro run
    obtain ⟨w, made⟩ := Option.isSome_iff_exists.mp ((compile?_release_iff c preset hs).mpr run)
    exact ⟨w, compiled releaseLayout c hs w made⟩
  · rintro ⟨w, rfl, ok⟩
    exact (extract releaseLayout).preserves c () () w ok

/-- Existentially hide the suffix while keeping the same public layout. -/
theorem elf_satisfiable_iff (c : ElfBootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w, (system releaseLayout).satisfies c () () w := by
  simp only [ElfBootClaim.Language, elf_executes_iff c preset]
  exact ⟨fun ⟨_, w, _, ok⟩ => ⟨w, ok⟩, fun ⟨w, ok⟩ => ⟨_, w, rfl, ok⟩⟩

end Packed

end SP1Clean.Export.BootTables
