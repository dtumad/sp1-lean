module

public import SP1Clean.Circuits.Channels.SP1Constraint
public import SP1Clean.Math.Bitwise
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Lookup
public import Clean.Circuit.Provable
public import Clean.Utils.Tactics
public import Clean.Utils.Tactics.ProvableStructDeriving
public import ToClean.Circuit.StructEvalLemmas
public import Mathlib.Tactic.IntervalCases

/-! # The static byte-lookup table (SP1's preprocessed `ByteChip`, as a Clean `Table`)

SP1's `ByteChip` (`crates/core/machine/src/bytes/`) is a **preprocessed** table whose rows are fixed,
generated once independent of the program. It covers the six byte opcodes of `byte_table()`
(`AND`/`OR`/`XOR`/`U8Range`/`LTU`/`MSB`, `events/byte.rs`); every chip that needs a byte operation
does **not** range-check in-circuit but instead `send_byte(opcode, a, b, c, mult)` into the Byte bus,
and a preprocessed receiver matches each send with a count multiplicity. The seventh `ByteOpcode`,
`Range`, is **not** among `byte_table()`'s six ops — its rows are received by SP1's separate
preprocessed `RangeChip` (`range/air.rs`), mirrored here by the complete indexed
`RangeChip.circuitFor` family
(`Proofs/Chips/ByteChip/RangeChip.lean`). This module's `ByteRowSpec` covers all seven opcodes, so
the one Lean Byte channel backs both preprocessed receivers.

This module is the Lean analog of that preprocessed table, modelled on Clean's own `ByteXorTable`
(`Clean/Tables/Xor/ByteXorTable.lean`): a `Table` whose membership is a **defining `Contains`
predicate**, not an enumeration of all `7 * 2^16` rows — so there is no `decide` over a giant table and
the well-formedness obligations are two-line. The defining predicate is exactly SP1's per-opcode byte
semantics, `ByteOpcode.constrain` (`Circuits/Channels/SP1Constraint.lean`), keyed by the opcode column. A
consuming circuit emits a lookup with `Circuit.lookup ByteTable ⟨opcode, a, b, c⟩` (the in-circuit half
of `send_byte`); the matching Byte `Channel` (`Circuits/Channels/Channels.lean`) carries the multiplicity for
the trace-level multiset balance against the `ByteChip` receiver. -/

@[expose] public section

open Clean

namespace SP1Clean

open SP1Clean (ByteOpcode)

/-- One byte-table row: the opcode column plus the three operand columns — SP1's
`AirInteraction.byte (op a b c)` shape (arity 4). -/
structure ByteRow (F : Type) where
  opcode : F
  a : F
  b : F
  c : F
deriving ProvableStruct
provable_struct_eval_lemmas ByteRow

/-- The byte-table membership predicate: the row is a valid byte-op tuple — some `ByteOpcode` whose
index matches the `opcode` column and whose `constrain` semantics hold on `(a, b, c)`. This *is* SP1's
preprocessed `ByteChip` content, stated semantically. -/
def ByteRowSpec {p : ℕ} (row : ByteRow (ZMod p)) : Prop :=
  ByteOpcode.constrainField row.opcode row.a row.b row.c

/-- The static byte table as a Clean `Table` (SP1's preprocessed `ByteChip`). Membership is the
defining `ByteRowSpec`; `Soundness`/`Completeness` are the class defaults (`= Contains`), so the two
well-formedness obligations close by `assumption`, axiom-clean — no enumeration of the `7 * 2^16` rows.
A consumer looks up with `Circuit.lookup ByteTable ⟨opcode, a, b, c⟩`. -/
def ByteTable {p : ℕ} : Table (ZMod p) ByteRow where
  name := "SP1Byte"
  Contains _ row := ByteRowSpec row

/-! ## Byte range checks via the table (the faithful replacement for `rangeCheck n`)

SP1 does not range-check in-circuit; it `send_byte(op, …)` into the Byte bus, so a range check *is*
a byte-bus lookup — but the two range forms have **different preprocessed receivers**: `U8Range` is
one of the `ByteChip`'s six `byte_table()` ops, while `Range` rows are received by SP1's separate
preprocessed `RangeChip` (`range/air.rs`), mirrored here by the complete indexed
`RangeChip.circuitFor` family
(`Proofs/Chips/ByteChip/RangeChip.lean`). The readers use two forms
(`Readers.CPUState` and `Readers.RTypeReader`):

- **`Range`** (`send_byte(Range, x, n, 0)`, `Range.constrain a b c := a.val < 2^b.val`) — the `n`-bit
  check used by all three RTypeReader access-timestamp checks (`< 2^16`, `< 2^8`) and CPUState's
  shifted `clk_0_16` (`< 2^13`). Modeled by `byteRangeCheckBits n`.
- **`U8Range`** (`send_byte(U8Range, …)`, all three operands `< 256`) — CPUState's `clk_16_24`.
  Modeled by `byteRangeCheck`.

Each is a `FormalAssertion` mirroring `Gadgets.ToBits.rangeCheck`'s `(n) (hn) (x)` / `(x)` call shape,
so it drops into the reader call sites; its meaning is *table membership* rather than a
bit-decomposition. -/

variable {p : ℕ} [Fact (2 ^ 17 < p)]

-- `local` so this convenience instance does not leak into importing files (a global `NeZero p`
-- derived from `Fact (2^17 < p)` would make downstream `omit [Fact (2^17 < p)] in` clauses illegal).
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The Range channel publishes its bounded operand, a released width and a zero unused field. -/
lemma byteRowSpec_range_fields (x w c : ZMod p) :
    ByteRowSpec (⟨6,x,w,c⟩ : ByteRow (ZMod p)) ↔ x.val < 2 ^ w.val ∧ w.val ≤ 16 ∧ c = 0 :=
  ByteOpcode.constrainField_six x w c

/-- Read a symbolic-width range bound from an authenticated lookup. -/
lemma byteRowSpec_range_val {x w c : ZMod p} (h : ByteRowSpec (⟨6,x,w,c⟩ : ByteRow (ZMod p))) :
    x.val < 2 ^ w.val :=
  ((byteRowSpec_range_fields x w c).mp h).1

/-- A Range row at a supported natural width is equivalent to the arithmetic range check. -/
lemma byteRowSpec_range (x : ZMod p) {n : ℕ} (width : n ≤ 16) :
    ByteRowSpec (⟨6,x,(n : ZMod p),0⟩ : ByteRow (ZMod p)) ↔ x.val < 2 ^ n := by
  have modulus : 2 ^ 17 < p := Fact.out
  rw [byteRowSpec_range_fields,ZMod.val_natCast_of_lt (by omega)]
  simp only [width,and_self,and_true]

/-- Sixteen-bit range requests use the widest released Range table. -/
lemma byteRowSpec_u16 (x : ZMod p) :
    ByteRowSpec (⟨6,x,((16 : ℕ) : ZMod p),0⟩ : ByteRow (ZMod p)) ↔ x.val < 2 ^ 16 :=
  byteRowSpec_range x (by decide : 16 ≤ 16)

/-- The numeric selector of a bitwise lookup chooses AND, OR or XOR on one byte.
The byte table already provides the cast and opcode uniqueness argument. -/
lemma byteRowSpec_byteOp {op : ZMod p} (r b c : ZMod p) (hop : op.val < 3) :
    ByteRowSpec (⟨op, r, b, c⟩ : ByteRow (ZMod p)) ↔
      (r.val < 256 ∧ b.val < 256 ∧ c.val < 256) ∧ r.val = byteOp op.val b.val c.val := by
  have decoded := ByteOpcode.constrainField_natCast (k := op.val) (by omega) r b c
  rw [ZMod.natCast_zmod_val] at decoded
  refine decoded.trans ?_
  interval_cases op.val <;> rfl

/-- A single U8Range lookup checks both operand bytes. -/
lemma byteRowSpec_u8range_pair (b c : ZMod p) :
    ByteRowSpec (⟨(3 : ZMod p), 0, b, c⟩ : ByteRow (ZMod p)) ↔ (b.val < 2 ^ 8 ∧ c.val < 2 ^ 8) := by
  rw [show ByteRowSpec _ ↔ _ from ByteOpcode.constrainField_three 0 b c]
  simp [ByteOpcode.constrain]

/-- The LTU lookup constrains three bytes and returns their unsigned comparison bit.
AluX0 uses the row `(1, opcode, 29)` to bound its opcode. -/
lemma byteRowSpec_ltu (a b c : ZMod p) :
    ByteRowSpec (⟨(4 : ZMod p), a, b, c⟩ : ByteRow (ZMod p)) ↔
      (a.val < 256 ∧ b.val < 256 ∧ c.val < 256) ∧ (a = 0 ∨ a = 1) ∧ (a = 1 ↔ b.val < c.val) :=
  ByteOpcode.constrainField_four a b c

/-- The MSB lookup returns the high bit of its input byte. -/
lemma byteRowSpec_msb (m x : ZMod p) :
    ByteRowSpec (⟨(5 : ZMod p), m, x, 0⟩ : ByteRow (ZMod p)) ↔
      (m.val < 256 ∧ x.val < 256) ∧ (m = 0 ∨ m = 1) ∧ (m = 1 ↔ 128 ≤ x.val) := by
  rw [show ByteRowSpec _ ↔ _ from ByteOpcode.constrainField_five m x 0]
  simp only [ByteOpcode.constrain,and_true]

/-! The in-circuit byte-op correctness is the byte channel's `Guarantees = ByteRowSpec` —
`byteRowSpec_u8range_pair`/`byteRowSpec_range` above are what consumers project the pull guarantee
through.
`ByteTable` is the conceptual preprocessed-`ByteChip` analog and the semantic backing for
`byteChannel.Guarantees`. -/

end SP1Clean
