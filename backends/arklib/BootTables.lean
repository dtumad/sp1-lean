import CleanArkLib.Machine
import SP1Clean.Export.NativeShardRealization
import SP1Clean.Export.BootExecution
import SP1Clean.FormalModel.ElfBootClaim

/-! # An exact table relation for bounded SP1 boot

There is one assignment of physical cells. In particular the public declaration flags
are constrained by the ECALL cells, without a second event tape. The opening supplies
the private boundary used to specialize the installation. Compiling this specialization
itself to public, fixed provider wiring is a separate obligation.
-/

namespace SP1Clean.Export.BootTables
open Air.Flat Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads (callsOfRows)
open NativeShard.SpatialReads.Payload
open Soundness.Target (GuestProgram)
open CleanArkLib
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

private abbrev F := ZMod SP1Prime

/-- At a fixed installation the generic table adapter recovers a complete released
execution and its public header. The boot relation below also binds the call sequence. -/
theorem shard_iff (ctx : InstalledAssembly.Context)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (header : SP1PublicIO F) :
    (∃ hs arrays, (TableSystem.system (description ctx)).satisfies hs header () arrays) ↔
      ∃ events, header = SP1StateBoundary.ofExecution ctx.source ctx.target ctx.commitments ∧
        FormalModel.Shard.ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments
          ctx.image ctx.source ctx.target events := by
  rw [TableSystem.language_iff (description ctx) (realizes ctx preset)]
  exact exists_congr fun _ => Soundness.Shard.interpretation_iff

/-- The declaration opcodes are positive 16-bit constants. This fixed lookup covers
the low limb even before any canonical-limb assumption about the physical cells. -/
def LowCode (x : F) (code : BitVec 64) : Prop :=
  ∃ i : Fin (SP1Prime / 65536), x = ((code.toNat + i.val * 65536 : Nat) : F)

private theorem lowCode_iff (x : F) (code : BitVec 64)
    (positive : 0 < code.toNat) (small : code.toNat < 65536) :
    LowCode x code ↔ x.val % 65536 = code.toNat := by
  have bound : x.val < 2130706433 := x.val_lt
  constructor
  · rintro ⟨i, eq⟩
    have hi : i.val < 32512 := i.isLt
    have lt : code.toNat + i.val * 65536 < SP1Prime := by unfold SP1Prime; omega
    rw [eq, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
    omega
  · intro h
    have lt : x.val / 65536 < 32512 := by omega
    refine ⟨⟨_, lt⟩, ?_⟩
    have eq : code.toNat + x.val / 65536 * 65536 = x.val := by omega
    rw [eq, ZMod.natCast_zmod_val]

private theorem low_word (w : Word F) : w.toBitVec64.toNat % 65536 = w[0].val % 65536 := by
  simp only [Word.toBitVec64, BitVec.toNat_ofNat, Word.toNat]
  omega

/-- Both fields are projections from the same physical row at offset zero. -/
def Declares (cells : List (Array F)) (code : BitVec 64) : Prop :=
  ∃ r ∈ cells, let row := HostCallLedger.input (Environment.fromArray r (.empty F))
              row.is_real = 1 ∧ LowCode row.op_a_memory.prev_value[0] code

private theorem canonical {policy : HostPolicy} {program : GuestProgram}
    {s t : ExecutionState} {es : List ExecutionEvent}
    (path : ExecutionPath policy program s es t) {e : CoreSyscallEvent}
    (mem : e ∈ es.filterMap ExecutionEvent.syscall?) : e.rawCode.toNat < 65536 := by
  induction path with
  | nil => simp at mem
  | @cons s m t event rest step _ ih =>
    cases event with
    | ordinary => exact ih mem
    | syscall call =>
      change e ∈ call :: rest.filterMap ExecutionEvent.syscall? at mem
      rcases List.mem_cons.mp mem with rfl | later
      · cases step with
        | syscall success =>
          obtain ⟨_,exec,_,_,_,_,_,rfl⟩ := HostState.step_observations success
          change exec.kind.code.toNat < 65536
          cases exec.kind <;> decide
      · exact ih later

private theorem declares_iff (cells : List (Array F)) (code : BitVec 64)
    (positive : 0 < code.toNat) (small : code.toNat < 65536)
    (codes : ∀ e ∈ callsOfRows cells, e.rawCode.toNat < 65536) :
    Declares cells code ↔ (callsOfRows cells).any (·.rawCode == code) = true := by
  let read (r : Array F) := HostCallLedger.input (Environment.fromArray r (.empty F))
  have mem (r : Array F) (hr : r ∈ cells) (active : (read r).is_real = 1) :
      syscallEventOfRow (read r) ∈ callsOfRows cells :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, decide_eq_true active⟩, rfl⟩
  have port (r : Array F) (hr : r ∈ cells) (active : (read r).is_real = 1) :
      LowCode (read r).op_a_memory.prev_value[0] code ↔ (syscallEventOfRow (read r)).rawCode = code := by
    have h := codes _ (mem r hr active)
    rw [lowCode_iff _ _ positive small, ← low_word, ← BitVec.toNat_inj]
    exact iff_of_eq (congrArg (· = code.toNat) (Nat.mod_eq_of_lt h))
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, active, hit⟩
    exact ⟨_, mem r hr active, beq_iff_eq.mpr ((port r hr active).mp hit)⟩
  · rintro ⟨e, he, codeEq⟩
    obtain ⟨row, used, rfl⟩ := List.mem_map.mp he
    obtain ⟨used, active⟩ := List.mem_filter.mp used
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp used
    have real := of_decide_eq_true active
    exact ⟨r, hr, real, (port r hr real).mpr (beq_iff_eq.mp codeEq)⟩

/-- Occupancy of the two authenticated ECALL lookups fixes both public flags. -/
def Flags (c : BootClaim) (cells : List (Array F)) : Prop :=
  (Declares cells SyscallKind.commit.code ↔ c.commitments.commit = true) ∧
  (Declares cells SyscallKind.commitDeferred.code ↔ c.commitments.commitDeferred = true)

private theorem flags_iff (c : BootClaim) (hs : List Bytes) (o : BootClaim.TargetOpening)
    (w : EnsembleWitness (assembly (context c hs (o.snapshot c))))
    (header : w.publicInput = (context c hs (o.snapshot c)).header)
    (checked : (description (context c hs (o.snapshot c))).checkWitness w = true) :
    let cells := (w.tables[58]'(by rw [← w.same_length, table_count]; decide)).table
    Flags c cells ↔ c.observesCalls (o.snapshot c).host (callsOfRows cells) = true := by
  intro cells
  let ctx := context c hs (o.snapshot c)
  obtain ⟨fit, valid, balanced⟩ := (EnsembleCheck.checkWitness_iff ..).mp checked
  obtain ⟨es, facts, _⟩ := soundness ctx (heights := w.heights) ⟨fit, w, header, rfl, valid, balanced⟩
  have tape := (checkExecution_iff ctx w es).mpr ⟨fit, valid, balanced, facts.executes.2⟩
  have accepted : EventTape.check ctx.source.clock ctx.target.clock (callsOfRows cells) es = true :=
    (Bool.and_eq_true_iff.mp tape).2
  have codes (e) (he : e ∈ callsOfRows cells) : e.rawCode.toNat < 65536 :=
    canonical facts.executes.2 ((EventTape.calls_perm accepted).mem_iff.mp he)
  rw [Flags, declares_iff cells _ (by decide) (by decide) codes, declares_iff cells _ (by decide) (by decide) codes]
  simp only [BootClaim.observesCalls, BootClaim.TargetOpening.snapshot, Bool.and_eq_true, beq_iff_eq,
    true_and, eq_self]
  exact and_congr Bool.eq_iff_iff.symm Bool.eq_iff_iff.symm

/-- Full table equations at the opened boundaries. An endpoint may have more than
one representation. Soundness uses the restored values, so minimality is unnecessary. -/
def Satisfies (c : BootClaim) (w : PhysicalWitness c) : Prop :=
  let ctx := context c w.hints w.target
  TableSystem.Satisfies (description ctx) w.heights ctx.header w.tables ∧
    ∃ cells, w.tables[58]? = some cells ∧ Flags c cells

/-- The public claim indexes the relation. There is no oracle input or side submission. -/
def system : ConstraintSystem :=
  ConstraintSystem.ofRelation (S := fun _ => Unit) (W := PhysicalWitness) fun c _ w => Satisfies c w

/-- Recover the exact original cells, including the declaration flags. -/
theorem satisfies_iff (c : BootClaim) (raw : PhysicalWitness c) :
    system.satisfies c () () raw ↔
      ∃ w : EnsembleWitness (assembly (context c raw.hints raw.target)),
        w.publicInput = (context c raw.hints raw.target).header ∧
        w.tables.map Table.table = raw.tables ∧ EnsembleWiring.heights w = raw.heights ∧
        checkRows c raw.hints raw.target w = true := by
  let ctx := context c raw.hints raw.target
  have slot (w : EnsembleWitness (assembly ctx)) : 58 < w.tables.length := by
    rw [← w.same_length, table_count]
    decide
  have atCall (w : EnsembleWitness (assembly ctx)) (same : w.tables.map Table.table = raw.tables) :
      raw.tables[58]? = some (w.tables[58]'(slot w)).table := by
    rw [← same, List.getElem?_map, List.getElem?_eq_getElem (slot w)]
    rfl
  change (TableSystem.system (description ctx)).satisfies raw.heights ctx.header () raw.tables ∧ _ ↔ _
  rw [TableSystem.satisfies_iff_native (description ctx) raw.heights ctx.header raw.tables]
  simp only [checkRows, checkRowsOn, checkHeader, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  constructor
  · rintro ⟨⟨w, built, shape, checked⟩, cells, located, flags⟩
    obtain ⟨header, same⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    rw [atCall w same] at located
    cases Option.some.inj located
    exact ⟨w, header, same, shape, ⟨(flags_iff c raw.hints raw.endpoint w header checked).mp flags, header⟩, checked⟩
  · rintro ⟨w, header, same, shape, ⟨obs, _⟩, checked⟩
    exact ⟨⟨w, (WitnessGeneration.assembleCells?_eq_some_iff ..).mpr ⟨header, same⟩, shape, checked⟩,
      _, atCall w same, (flags_iff c raw.hints raw.endpoint w header checked).mpr obs⟩

/-- Soundness and completeness preserve the private hint suffix. -/
theorem executes_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    c.Executes hs ↔ ∃ w : PhysicalWitness c, w.hints = hs ∧ system.satisfies c () () w := by
  constructor
  · intro run
    obtain ⟨w, made⟩ := Option.isSome_iff_exists.mp ((compileOpened?_isSome_iff c budget hs).mpr run)
    have valid := (w.physical.accepted_iff.mp (physical_accepted made)).2
    refine ⟨w.physical, ?_, (satisfies_iff ..).mpr valid⟩
    unfold compileOpened? at made
    split at made
    · contradiction
    · split at made
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
        rfl
      · contradiction
  · rintro ⟨w, rfl, accepted⟩
    obtain ⟨_, _, _, _, checked⟩ := (satisfies_iff ..).mp accepted
    exact checkRows_sound checked

theorem language_iff (c : BootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w, system.satisfies c () () w := by
  simp only [BootClaim.Language, executes_iff c budget]
  exact ⟨fun ⟨_, w, _, ok⟩ => ⟨w, ok⟩, fun ⟨w, ok⟩ => ⟨_, w, rfl, ok⟩⟩

/-- At the ELF interface the public loader determines the type of the private data.
An invalid ELF has no assignment, even with arbitrary private hints. -/
def Assignment : Option BootClaim → Type
  | none => PEmpty
  | some c => PhysicalWitness c

/-- Evaluate the table relation at the public decoding. -/
def accepts : (b : Option BootClaim) → Assignment b → Prop
  | none, _ => False
  | some c, w => Satisfies c w

/-- The ELF file, public inputs, limits, exit code, output and commitments index
the constraint system. No parsed image has to be sent with the assignment. -/
def elfSystem : ConstraintSystem :=
  ConstraintSystem.ofRelation (Idx := ElfBootClaim) (S := fun _ => Unit)
    (W := fun c => Assignment c.resolve?) fun c _ => accepts c.resolve?

/-- Project the private input suffix from the assignment. -/
def suffix : (b : Option BootClaim) → Assignment b → List Bytes
  | none, w => PEmpty.elim w
  | some _, w => w.hints

/-- The original bounded Sail/PolyFun execution relation as an ArkLib problem. -/
def execution : ConstraintSystem :=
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
def extract : ConstraintSystem.Hom elfSystem execution where
  index c := c
  stmt _ _ := ()
  oStmt _ _ _ := ()
  wit c _ _ := suffix c.resolve?
  preserves c _ _ := accepted_execution c _ rfl

/-- At each *particular* hint suffix, satisfiability is complete as well as sound.
The statement includes the loader failure case. -/
theorem elf_executes_iff (c : ElfBootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    c.Executes hs ↔ ∃ w, extract.wit c () () w = hs ∧ elfSystem.satisfies c () () w := by
  constructor
  · rintro ⟨image, loaded, run⟩
    obtain ⟨w, same, ok⟩ := (executes_iff (c.withImage image) budget hs).mp run
    change ∃ w : Assignment c.resolve?, suffix c.resolve? w = hs ∧ accepts c.resolve? w
    rw [show c.resolve? = some (c.withImage image) by simp [ElfBootClaim.resolve?, loaded]]
    exact ⟨w, same, ok⟩
  · rintro ⟨w, rfl, ok⟩
    exact extract.preserves c () () w ok

/-- Exact language equality with the single ArkLib relation indexed by ELF bytes. -/
theorem elf_satisfiable_iff (c : ElfBootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w, elfSystem.satisfies c () () w := by
  simp only [ElfBootClaim.Language, elf_executes_iff c budget]
  exact ⟨fun ⟨_, w, _, ok⟩ => ⟨w, ok⟩, fun ⟨w, ok⟩ => ⟨_, w, rfl, ok⟩⟩

end SP1Clean.Export.BootTables
