module

public import BootTables.Packed
public import BootTables.Parameters
import SP1Clean.Export.BootChangeRegistry

/-! # A public field assignment for bounded SP1 boot

The layout, reference assembly, port names, initial memory and capacities
are functions of the ELF claim. All endpoint parameters come from the
shared header, advice, edits and two fixed tuples of terminal values.
The decoded assembly is used only in the proof. Its public specialization
preserves the same assignment even on the soundness path.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Public
open Circuit Air.Flat Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload
open CleanArkLib CleanArkLib.TableSystem.Slots

attribute [local irreducible] assembly

variable (layout : Packed.Policy) (c : BootClaim) (w : EditWitness c (layout c))
  (q : BootQueueSeal.Counters SP1Field) (z : BootPayload.Measurements SP1Field)

/-- All replacements are mandatory. The RAM opening also supplies the bytes
that contribute to both payload terminals. -/
@[expose] def checks (cells : Array SP1Field) : List FixedCheck :=
  ⟨[Registers.position], Registers.Installed c (layout c).tables w.edits cells⟩ ::
  ⟨[Ram.position], Terminals.Charged c (layout c) w cells z⟩ ::
    Packed.sharedProviders layout c w cells

private theorem covers (cells : Array SP1Field) :
    ∀ i ∈ RowInstallation.replaced, ∃ check ∈ checks layout c w z cells, i ∈ check.positions := by
  intro i member
  have order : (checks layout c w z cells).flatMap FixedCheck.positions = [96, 97, 86, 123, 87, 108, 105, 110] := rfl
  have perm : RowInstallation.replaced.Perm [96, 97, 86, 123, 87, 108, 105, 110] := by decide
  apply List.mem_flatMap.mp
  rw [order]
  exact perm.mem_iff.mp member

/-- The sole demand outside the ordinary verifier ports. Its count charges
only live entries. The same edits are checked against the source and target banks. -/
@[expose] def Tables : Prop :=
  let program := Parameters.program c (layout c)
  let s := program.bind (Parameters.assignment w q z)
  s.Holds (size SP1PublicIO) FinalMemoryChange.channel.toRaw (checks layout c w z w.cells.toArray)
    program.memory (BootChangePorts.count w.edits)
    (toElements (M := FinalMemoryChange.Opening (layout c).words) w.edits) w.cells

/-- All values of this relation are bounded field objects. No decoded
snapshot, event trace or native checker is an input to the relation. -/
@[expose] def Holds : Prop :=
  Packed.InRange c (layout c) ∧ Controls w ∧ Terminals.Clock w.cells.toArray ∧ Terminals.Queues c w q ∧
    BootGuards.Checked HintNodes.add c w.advice (BootGuards.header w) ∧
    Tables layout c w q z ∧ Declarations.Installed c (layout c).tables w.cells.toArray

private theorem charged (ok : Tables layout c w q z) :
    Terminals.Charged c (layout c) w w.cells.toArray z :=
  ok.1.1 ⟨[Ram.position], Terminals.Charged c (layout c) w w.cells.toArray z⟩
    (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem transport {m n : Nat} (test : {k : Nat} → Vector SP1Field k → Prop)
    (x : Vector SP1Field m) (y : Vector SP1Field n) (same : x.toArray = y.toArray) : test x ↔ test y := by
  have len : m = n := by simpa using congrArg Array.size same
  subst n
  obtain rfl : x = y := Vector.toArray_inj.mp same
  rfl

private theorem tables_iff (safe : (layout c).Safe c)
    (controls : w.Controls) (range : Packed.InRange c (layout c))
    (valid : BootGuards.Valid w)
    (queues : q = BootQueueSeal.encode c (c.boot w.hints).host.io.hints w.packed.target.host.io.hints)
    (measured : BootPayload.Measured c.limits.boundaryBytes
      ((c.boot w.hints).resources .boundaryBytes) (w.packed.target.resources .boundaryBytes) z) :
    Tables layout c w q z ↔
      WithRam (context c w.hints w.packed.target) (layout c).tables w.packed.installed w.edits c
        (BootGuards.header w) (Packed.sharedProviders layout c w w.packed.installed.toArray)
        (Terminals.Charged c (layout c) w w.packed.installed.toArray z) := by
  let ctx := context c w.hints w.packed.target
  let caps := capacities ctx (layout c).tables
  have bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size := by
    simpa only [caps, capacities, Vector.toList_cast] using safe.2.2.2.2.2
  have small : Gadgets.ByteChunks.cost w.packed.target.host.io.hints < SP1Prime :=
    (queue_cost_le ((ResourceBoundary.checkBounds_iff ..).mp valid.2.2.2).2.1).trans_lt
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) safe.2.2.1))
  have space := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) range.1
  have pre := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) space
  let install := RowInstallation.setup c (layout c).tables (BootVerifier.literals c w.hints w.packed.target)
    (const (M := fields 3) z.1, const (M := fields 3) z.2)
  let opened := w.packed.installed
  let ch := (FinalMemoryChange.channel (p := SP1Prime)).toRaw
  let ports := BootChangePorts.ports (varFromOffset (F := SP1Field) (FinalMemoryChange.Opening (layout c).words) 0)
  let x := toElements (M := FinalMemoryChange.Opening (layout c).words) w.edits
  have same : opened.toArray = w.cells.toArray := fields_eq w.packed
  have frame : BootGuards.header w = SlotEnsemble.header SP1PublicIO
      (Environment.fromArray opened.toArray (.empty SP1Field)) := by rw [same]
  have alignment := RowInstallation.aligned c (layout c).tables w.hints w.packed.target small pre
    _ (covers layout c w z opened.toArray) measured
  dsimp only [Tables]
  rw [Parameters.bind_eq, BootGuards.values_eq w controls valid space range.2 queues]
  refine (transport (fun cells => install.Holds (size SP1PublicIO) ch
    (checks layout c w z cells.toArray) ports (BootChangePorts.count w.edits) x cells)
    w.cells opened same.symm).trans ?_
  rw [frame]
  exact alignment.holds_iff (change_registered ctx) (lookupFree ctx) bounded
    ports (BootChangePorts.count w.edits) x opened

/-- No trusted terminal or readiness premise. In the forward direction the
publicly installed checks themselves supply the inputs to the comparison. -/
theorem holds_iff (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c) :
    Holds layout c w q z ↔ Packed.WithTerminals layout c w q z := by
  constructor
  · rintro ⟨range, control, clock, counters, guards, tables, decls⟩
    have good := (controls_iff w).mp control
    have small : c.limits.boundaryBytes ≤ 2^29+124 := preset.2.2.2.2.2.2.2.2.2.1
    have alloc : c.limits.allocatedHints < SP1Prime :=
      Nat.lt_of_le_of_lt preset.2.2.2.2.1 (by decide)
    have measured := ((Terminals.charged_iff w _ good small safe.1 safe.2.1 z).mp
      (charged layout c w q z tables)).2
    have queues := (Terminals.queues_iff w good (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) range.1)
      alloc q).mp counters
    rw [HintNodes.add_eq] at guards
    have valid := (BootGuards.checked_iff w good ((Terminals.clock_iff _).mp clock)
      (small.trans_lt (by decide)) measured).mp guards
    exact ⟨range, control, clock, counters, (tables_iff layout c w q z safe good range valid
      queues measured).mp tables, decls⟩
  · intro ok
    obtain ⟨accepted, queues, measured, _⟩ :=
      (Packed.withTerminals_iff layout c preset safe w q z).mp ok
    have guards := Packed.withTerminals_guards layout c preset safe w ok
    have valid := Packed.boundary_of_satisfies layout c w accepted
    obtain ⟨range, control, clock, counters, tables, decls⟩ := ok
    exact ⟨range, control, clock, counters, guards, (tables_iff layout c w q z safe
      ((controls_iff w).mp control) range valid queues measured).mpr tables, decls⟩

/-- The two small tuples are internal field variables at a fixed width. -/
@[expose] def Satisfies : Prop :=
  c.limits.LE InstalledAssembly.fixedProviderPreset ∧ (layout c).Safe c ∧
    ∃ q z, Holds layout c w q z

/-- Public bounds are checked once at setup. They are never obligations
on a submitted witness or conditions on the native execution. -/
theorem satisfies_iff :
    Satisfies layout c w ↔ c.limits.LE InstalledAssembly.fixedProviderPreset ∧
      (layout c).Safe c ∧ Packed.Satisfies layout c w := by
  unfold Satisfies
  refine and_congr_right fun preset => and_congr_right fun safe => ?_
  rw [Packed.terminals_iff layout c preset safe w]
  exact exists_congr fun q => exists_congr fun z => holds_iff layout c w q z preset safe

/-- Run the existing decision procedure on exactly the same bounded input. -/
theorem check_iff (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (safe : (layout c).Safe c) : w.check = true ↔ Satisfies layout c w := by
  rw [satisfies_iff, and_iff_right preset, and_iff_right safe, w.check_iff, Packed.satisfies_iff,
    slot_check_iff c _ safe.2.2.2.2.2]

/-- The loader determines the public boot claim or the empty witness type. -/
@[expose] def accepts : (b : Option BootClaim) → Packed.Assignment layout b → Prop
  | none, _ => False
  | some c, w => Satisfies layout c w

/-- The index contains the ELF bytes, public inputs, commitments, output,
exit code and limits. The verifier chooses the capacity policy once. -/
@[expose] def system : ConstraintSystem :=
  ConstraintSystem.ofRelation (Idx := ElfBootClaim) (S := fun _ => Unit)
    (W := fun c => Packed.Assignment layout c.resolve?) fun c _ => accepts layout c.resolve?

local instance (a b : ResourceLimits) : Decidable (a.LE b) := by
  unfold ResourceLimits.LE
  infer_instance

/-- The executable path first checks both public bounds, including on
layouts too large for an occurrence guard. The loader runs once. -/
@[expose] def check : (b : Option BootClaim) → Packed.Assignment layout b → Bool
  | none, v => PEmpty.elim v
  | some c, v => decide (c.limits.LE InstalledAssembly.fixedProviderPreset) && decide ((layout c).Safe c) && v.check

/-- The ELF decision procedure rejects unsafe budgets and out-of-preset
claims itself. Its correctness has no hypothesis about the caller. -/
theorem checkAssignment_iff (elf : ElfBootClaim) (v : Packed.Assignment layout elf.resolve?) :
    check layout elf.resolve? v = true ↔ (system layout).satisfies elf () () v := by
  change _ ↔ accepts layout elf.resolve? v
  generalize elf.resolve? = b at *
  cases b with
  | none => cases v
  | some c =>
    change (decide (c.limits.LE InstalledAssembly.fixedProviderPreset) && decide ((layout c).Safe c) && (v : EditWitness c (layout c)).check) = true ↔
      Satisfies layout c v
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨preset, safe⟩, ok⟩
      exact (check_iff layout c v preset safe).mp ok
    · intro ok
      exact ⟨⟨ok.1, ok.2.1⟩, (check_iff layout c v ok.1 ok.2.1).mpr ok⟩

private theorem preserves (b : Option BootClaim) (v : Packed.Assignment layout b)
    (ok : accepts layout b v) : Packed.accepts layout b v := by
  cases b with
  | none => cases v
  | some c => exact ((satisfies_iff layout c v).mp ok).2.2

/-- The identity on assignments. There is no residual proof or native submission. -/
@[expose] def forget : ConstraintSystem.Hom (system layout) (Packed.system layout) where
  index c := c
  stmt _ _ := ()
  oStmt _ _ _ := ()
  wit _ _ _ w := w
  preserves c _ _ := by exact preserves layout c.resolve?

/-- Recover the executing private suffix for every accepting ELF assignment. -/
@[expose] def extract : ConstraintSystem.Hom (system layout) execution :=
  (Packed.extract layout).comp (forget layout)

/-- Throughout the full release preset, the compiler's existing field vector
is sufficient and the two systems agree on *every* vector. -/
theorem release_iff (elf : ElfBootClaim) (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset)
    (v : Packed.Assignment releaseLayout elf.resolve?) :
    (system releaseLayout).satisfies elf () () v ↔ (Packed.system releaseLayout).satisfies elf () () v := by
  change accepts releaseLayout elf.resolve? v ↔ Packed.accepts releaseLayout elf.resolve? v
  generalize decoded : elf.resolve? = b at *
  cases b with
  | none => cases v
  | some c =>
    have bound : c.limits.LE InstalledAssembly.fixedProviderPreset := by
      obtain ⟨image, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact preset
    exact (satisfies_iff releaseLayout c v).trans
      ((and_iff_right bound).trans (and_iff_right (releaseLayout_safe c bound)))

theorem compiled (elf : ElfBootClaim) (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) (v : Packed.Assignment releaseLayout elf.resolve?)
    (made : Packed.compile? releaseLayout hs elf.resolve? = some v) :
    (extract releaseLayout).wit elf () () v = hs ∧ (system releaseLayout).satisfies elf () () v := by
  obtain ⟨suffix, ok⟩ := Packed.compiled releaseLayout elf hs v made
  exact ⟨suffix, (release_iff elf preset v).mpr ok⟩

/-- The compiler and extractor preserve the particular private hint tape. -/
theorem elf_executes_iff (elf : ElfBootClaim) (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) :
    elf.Executes hs ↔ ∃ v, (extract releaseLayout).wit elf () () v = hs ∧
      (system releaseLayout).satisfies elf () () v := by
  constructor
  · intro run
    obtain ⟨v, made⟩ := Option.isSome_iff_exists.mp ((Packed.compile?_release_iff elf preset hs).mpr run)
    exact ⟨v, compiled elf preset hs v made⟩
  · rintro ⟨v, rfl, ok⟩
    exact (extract releaseLayout).preserves elf () () v ok

/-- Exact language equality on the release preset, including loader failures. -/
theorem elf_satisfiable_iff (elf : ElfBootClaim) (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset) :
    elf.Language ↔ ∃ v, (system releaseLayout).satisfies elf () () v := by
  rw [Packed.elf_satisfiable_iff elf preset]
  exact exists_congr fun v => (release_iff elf preset v).symm

end SP1Clean.Export.BootTables.Public
