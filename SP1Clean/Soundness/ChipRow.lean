module

public import SP1Clean.Soundness.RowView
import SP1Clean.Semantics.Sail.SailWrap
import SP1Clean.Math.Word
public import SP1Clean.Soundness.RowEffectDefs

/-! # Heterogeneous instruction rows

A chip packages its input and column types, projections, specification and
Sail step proof. A `ChipRow` carries an input and its committed columns for
exactly that chip. All rows project to `Trace.RowView`, whose active selector
is the one gating the chip's bus emissions.

The field modulus and its bounds are explicit parameters so Lean can infer
the dependent fields at construction sites.
-/

public section

open Clean

open LeanRV64D
namespace SP1Clean.Soundness

open SP1Clean
open Sail LeanRV64D LeanRV64D.Functions

/-- A chip's registration into the heterogeneous trace: its input/column type maps and the projections
the soundness capstone consumes. `advance` is the chip's verified target-execution step — on a real row, the
chip `Spec` drives one real Sail `try_step` to the row's committed `RowEffect`, whose own register/PC read
(and, for J-type, immediate-decode) preconditions are quantified internally per kind via `advanceReady`. -/
structure ChipKind (p : ℕ) [Fact p.Prime] [Fact (2 ^ 17 < p)] where
  /-- The chip's SP1 `MachineAir::name()` string (e.g. `"Add"`) — its stable, auditable identity in the
  coverage table (`Soundness/Coverage.lean`) and the registry. Non-dependent and placed **first** so the
  explicit `(p)` parameterization and the dependent `kind`-field inference noted above are undisturbed. -/
  name : String
  /-- The chip's input type map (e.g. `AddChip.Inputs`). -/
  Inputs : TypeMap
  /-- The chip's committed-column type map (e.g. `AddChip.Columns`). -/
  Cols : TypeMap
  /-- Typeclass evidence retained with the heterogeneous descriptor so downstream decoders can use
  the dependent input type without re-discovering it through an opaque chip constant. -/
  [provableInputs : ProvableType Inputs]
  /-- Typeclass evidence for the committed-column representation. -/
  [provableCols : ProvableType Cols]
  /-- The chip-agnostic bus view (shared reader blocks, `is_real`, the rd write value, the opcode). -/
  view : Inputs (ZMod p) → Cols (ZMod p) → Trace.RowView (ZMod p)
  /-- Optional projection of the generic aligned RAM access composed by load/store chips. Register-
  only chips retain the default `none`. The projection is authenticated later against the chip's
  exact evaluated Memory interaction list; it is not treated as self-validating metadata. -/
  ramAccess : Inputs (ZMod p) → Cols (ZMod p) → Option (Trace.RamAccessView (ZMod p)) :=
    fun _ _ => none
  /-- The per-row in-circuit contract — the chip's verified `Spec` (e.g. `AddChip.Spec`). -/
  chipSpec : Inputs (ZMod p) → Cols (ZMod p) → ProverData (ZMod p) → Prop
  /-- The remaining row facts used by this chip's step proof. The grounding
  contract derives them from the actual constraints, decode and memory pulls. -/
  advanceReady : Inputs (ZMod p) → Cols (ZMod p) → Semantics.GuestProgram → SailState → Prop
  /-- Every chip descriptor proves a real Sail step and its complete row effect.
  The proof is required when the descriptor is constructed, including for x0
  destinations and instructions that update RAM. -/
  advance : ∀ (inp : Inputs (ZMod p)) (cols : Cols (ZMod p)) (data : ProverData (ZMod p))
      (prog : Semantics.GuestProgram) (s : SailState),
    (view inp cols).is_real = 1 →
    chipSpec inp cols data →
    Semantics.SailConfigured s → Semantics.RomLoaded prog s →
    s.regs.get? Register.PC = some (Soundness.rcvPcOf (stateAccess (view inp cols))) →
    Soundness.ValueOperandsBound (view inp cols) s →
    Semantics.decodedInROM prog (programAccess (view inp cols)).toRow →
    advanceReady inp cols prog s →
    ∃ s', Semantics.SailStep s s' ∧ Soundness.RowEffect prog (view inp cols) s s'

/-- A committed trace row: a chip `kind` together with that chip's inputs + committed column struct. The
dependent `inputs`/`cols` fields take their types from `kind`, so a `List (ChipRow p)` freely interleaves
rows of different chips. -/
structure ChipRow (p : ℕ) [Fact p.Prime] [Fact (2 ^ 17 < p)] where
  kind : ChipKind p
  inputs : kind.Inputs (ZMod p)
  cols : kind.Cols (ZMod p)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The chip-agnostic bus view (projects through `r.kind`). -/
@[expose] def ChipRow.view (r : ChipRow p) : Trace.RowView (ZMod p) := r.kind.view r.inputs r.cols

/-- The optional physical RAM-access projection registered by a load/store row. -/
@[expose] def ChipRow.ramAccess (r : ChipRow p) : Option (Trace.RamAccessView (ZMod p)) :=
  r.kind.ramAccess r.inputs r.cols

/-- The row's `is_real` selector (= the input selector the buses gate on). -/
@[expose] def ChipRow.is_real (r : ChipRow p) : ZMod p := r.view.is_real

/-- The per-row in-circuit contract — the chip's verified `Spec`, the hypothesis the capstone consumes.
(`data`-first arg order keeps `r.chipSpec data` working by dot notation.) -/
@[expose] def ChipRow.chipSpec (data : ProverData (ZMod p)) (r : ChipRow p) : Prop :=
  r.kind.chipSpec r.inputs r.cols data

end SP1Clean.Soundness
