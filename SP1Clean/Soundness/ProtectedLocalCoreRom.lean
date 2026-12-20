module

import SP1Clean.Soundness.ProtectedStoreFootprints
public import SP1Clean.Soundness.LocalCoreDecode

/-! # Uniform write footprints of decoded local instructions

A property of every supported decoded instruction row follows from its store cases alone: the
other instruction views have no memory write. The host assembly's ROM write exclusion applies this
to its authenticated store footprints.
-/

public section

open Clean

namespace SP1Clean.Soundness.ProtectedLocalCore

open Circuit Air.Flat SP1Clean.Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- Only the four store families need byte permissions; all other instruction views have no RAM write. -/
theorem supported_write_property (property : Trace.RowView (ZMod p) → Prop)
    (noWrite : ∀ row, row.commit.memWrite = none → property row) (id : InstructionChipId)
    (env : Environment (ZMod p))
    (byte : id = .storeByte →
      ((StoreByteChip.component (p := p)).rowInput env).is_real = 1 →
      property (StoreByteChip.rowView
        ((StoreByteChip.component (p := p)).rowInput env)
        ((StoreByteChip.component (p := p)).rowOutput env)))
    (half : id = .storeHalf →
      ((StoreHalfChip.component (p := p)).rowInput env).is_real = 1 →
      property (StoreHalfChip.rowView
        ((StoreHalfChip.component (p := p)).rowInput env)
        ((StoreHalfChip.component (p := p)).rowOutput env)))
    (word : id = .storeWord →
      ((StoreWordChip.component (p := p)).rowInput env).is_real = 1 →
      property (StoreWordChip.rowView
        ((StoreWordChip.component (p := p)).rowInput env)
        ((StoreWordChip.component (p := p)).rowOutput env)))
    (double : id = .storeDouble →
      ((StoreDoubleChip.component (p := p)).rowInput env).is_real = 1 →
      property (StoreDoubleChip.rowView
        ((StoreDoubleChip.component (p := p)).rowInput env)
        ((StoreDoubleChip.component (p := p)).rowOutput env)))
    : let chip := (supportedChipFor (p := p) id)
      (chip.kind.view (chip.table.rowInput env) (chip.table.rowOutput env)).is_real = 1 →
      property (chip.kind.view (chip.table.rowInput env) (chip.table.rowOutput env)) := by
  dsimp only
  cases id with
  | storeByte =>
    intro active
    exact byte rfl active
  | storeHalf =>
    intro active
    exact half rfl active
  | storeWord =>
    intro active
    exact word rfl active
  | storeDouble =>
    intro active
    exact double rfl active
  | jal | jalr | uType =>
    intro _
    apply noWrite
    exact Trace.CommitEffect.destination_memWrite _
  | _ => intro _; exact noWrite _ rfl

end SP1Clean.Soundness.ProtectedLocalCore
