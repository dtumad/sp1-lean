module

public import BootTables.RowInstallation
public import SP1Clean.Export.BootChangePorts
public import SP1Clean.FormalModel.ElfBootClaim

/-! # Shared polynomial inputs of the three terminal rows and verifier

The boundary expressions have a separate variable range. We evaluate these
coefficients first, then bind the local variables of each physical row.
Consequently a row's zero extension never captures a parameter variable.
The same coefficient supplies every occurrence in the row and verifier.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Parameters
open Circuit Air.Flat Semantics FormalModel BootExecution BootWriteCursor
open CleanArkLib.TableSystem.Slots NativeShard.SpatialReads.Payload SlotEnsemble

/-- Every variable of the coefficient polynomials belongs to one of these four
pieces. The header is read from the submitted cells, without a second copy. -/
abbrev Input (c : BootClaim) (cap : AdviceCapacity) :=
  ProvablePair (Advice cap c.publicInputs.replies.length)
    (ProvablePair SP1PublicIO (ProvablePair BootQueueSeal.Counters BootPayload.Measurements))

/-- The complete parameter list, in order. The only other inputs to the
table equations are the public claim and the row-local wires. -/
structure Values (R : Type) where
  queue : BootQueueSeal.Counters R
  high : R
  low : R
  retirement : OrdinaryObservation.State R
  stop : WriteEffects.StreamCursor R
  initial : fields 3 R
  final : fields 3 R
deriving ProvableStruct
provable_struct_eval_lemmas Values

@[expose] def expressions (c : BootClaim) {cap : AdviceCapacity} (x : Var (Input c cap) SP1Field) : Var Values SP1Field :=
  let h := x.2.1
  ⟨x.2.2.1, h.final_clk_high, h.final_clk_low, BootSailGuard.terminal x.1,
    cursorExpr c x.1 (parts h).address, x.2.2.2.1, x.2.2.2.2⟩

@[expose] def values (c : BootClaim) {cap : AdviceCapacity} (x : Input c cap SP1Field) : Values SP1Field :=
  let h := x.2.1
  ⟨x.2.2.1, h.final_clk_high, h.final_clk_low, BootSailGuard.terminal x.1,
    cursor c x.1 (parts h).address, x.2.2.2.1, x.2.2.2.2⟩

/-- This evaluation identity holds even on inconsistent field assignments.
It uses neither bit assumptions nor the correctness of the opening. -/
theorem eval_expressions (env : Environment SP1Field) (c : BootClaim) {cap : AdviceCapacity}
    (x : Var (Input c cap) SP1Field) :
    eval env (expressions c x) = values c (eval env x) := by
  rcases x with ⟨a, h, q, z⟩
  simp only [expressions, values, CircuitType.eval_var_provablePair]
  rw [ProvableStruct.Clean.eval_eq_eval (α := Values)]
  simp only [circuit_norm]
  constructor
  · simpa only [circuit_norm] using BootSailGuard.eval_terminal env a
  · simpa only [circuit_norm] using (eval_cursorExpr env c a (parts h).address).trans
      (congrArg (cursor c (eval env a)) (eval_clock env h))

/-- The coefficient vector of the public installation. -/
@[expose] def wires (c : BootClaim) (cap : AdviceCapacity) : Var Values SP1Field :=
  expressions c (varFromOffset (Input c cap) 0)

/-- The public table installation. The two functions bind only the coefficient
expressions. Offsets, fixed cells, channel names, arities and the padded memory
pulls are stored before a field assignment is available. -/
structure Program where
  parameters : Var Values SP1Field
  layout : List (Block SP1Field)
  channels : List (RawChannel SP1Field)
  row : Var Values SP1Field → Nat → Component SP1Field → Equations SP1Field
  verifier : Var Values SP1Field → List (AbstractInteraction SP1Field)
  memory : List (AbstractInteraction SP1Field)

/-- Installation needs only the loaded claim and the public budget. -/
@[expose] def program (c : BootClaim) (l : Layout) : Program :=
  let terms (v : Var Values SP1Field) : BootVerifier.Terms :=
    BootGuards.bind c v.queue v.high v.low v.retirement v.stop
  let ref := context c [] (c.boot [])
  { parameters := wires c l.advice
    layout := blocks (assembly ref) (capacities ref l.tables)
    channels := (assembly ref).channels
    row := fun v => RowInstallation.row (terms v) (v.initial, v.final)
    verifier := fun v => BootVerifier.interactions c (terms v) []
    memory := BootChangePorts.ports (varFromOffset (FinalMemoryChange.Opening l.words) 0) }

/-- Inspect the layout and the open equations directly at an ELF claim.
A loader failure has no installation. Capacity and preset guards are
checked separately by the relation. -/
@[expose] def install? (policy : BootClaim → Layout) (elf : ElfBootClaim) : Option Program :=
  elf.resolve?.map fun c => program c (policy c)

/-- Close only the parameters. The row, header and demand variables stay free. -/
@[expose] def Program.bind (p : Program) (env : Environment SP1Field) : Installation SP1Field :=
  let v := eval env p.parameters
  let args : Var Values SP1Field :=
    ⟨BootQueueSeal.literals v.queue, .const v.high, .const v.low, const v.retirement,
      const v.stop, const (M := fields 3) v.initial, const (M := fields 3) v.final⟩
  ⟨p.layout, p.row args, p.channels, p.verifier args⟩

@[expose] def assignment {c : BootClaim} {l : Layout} (w : EditWitness c l)
    (q : BootQueueSeal.Counters SP1Field) (z : BootPayload.Measurements SP1Field) : Environment SP1Field :=
  .fromInput (Input := Input c l.advice) (w.advice, BootGuards.header w, q, z) (.empty SP1Field)

/-- The public expressions produce exactly the parameters needed by the
comparison theorem on arbitrary submitted fields. -/
theorem bind_eq (c : BootClaim) (l : Layout) (w : EditWitness c l)
    (q : BootQueueSeal.Counters SP1Field) (z : BootPayload.Measurements SP1Field) :
    (program c l).bind (assignment w q z) = RowInstallation.setup c l.tables
      (BootGuards.values c w.advice (BootGuards.header w) q)
      (const (M := fields 3) z.1, const (M := fields 3) z.2) := by
  have read : eval (assignment w q z) (varFromOffset (F := SP1Field) (Input c l.advice) 0) =
      (w.advice, BootGuards.header w, q, z) :=
    ProvableType.Clean.eval_fromInput_varFromOffset_zero (Input := Input c l.advice) _ _
  dsimp only [Program.bind, program, wires]
  rw [eval_expressions, read]
  rfl

end SP1Clean.Export.BootTables.Parameters
