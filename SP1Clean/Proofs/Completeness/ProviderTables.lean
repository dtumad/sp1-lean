module

public import SP1Clean.Proofs.Completeness.ProviderInteractions
public import SP1Clean.Machine.Ledger.CleanLedger

/-! # From provider rows to table ledgers

`ProviderInteractions` proves what one built row emits. The `*_traceTable_actualAccesses`
theorems lift that result to a whole table. They preserve the order of occurrences and read
each field count through `signedVal`, including zero and negative representatives.

When every aggregate count satisfies `MultiplicityFits`, the `*_traceTable_cleanAccesses`
corollaries recover the intended natural counts as integers. This capacity condition belongs
to the trace generator. The circuit only sees the count modulo the field characteristic.
-/

public section

namespace SP1Clean.Soundness

open Air.Flat (Table)
open LookupAccessList (accessAt keyOf multOf)

variable {p : ℕ}

/-! ## Counting provider occurrences -/

/-- Replace only an access's multiplicity by the centered representative of an actual field
multiplicity. -/
@[expose] def withFieldMultiplicity (access : LookupAccess) (multiplicity : ZMod p) : LookupAccess :=
  (access.1, access.2.1, access.2.2.1, signedVal multiplicity)

/-- One provider occurrence's access with the multiplicity the built Clean row actually carries. -/
@[expose] def actualProviderAccess (access : LookupAccess) (multiplicity : ℕ) : LookupAccess :=
  withFieldMultiplicity (p := p) access (multiplicity : ZMod p)

/-- Restoring the intended count is the only step that needs a multiplicity bound.
The key stays fixed, so the equality is pointwise even for repeated keys and padding. -/
private theorem map_actualProviderAccess_eq {Entry : Type} {entries : List Entry}
    (access : Entry → LookupAccess) (count : Entry → ℕ)
    (fits : ∀ e ∈ entries, signedVal (count e : ZMod p) = multOf (access e)) :
    (entries.map fun e => actualProviderAccess (p := p) (access e) (count e)) =
      entries.map access :=
  List.map_congr_left fun e he => congrArg (accessAt (keyOf (access e))) (fits e he)

/-! ## The cast round trips -/

variable [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- A natural that fits the field's guaranteed headroom round-trips through `ZMod.val`. Every
operand cell below reduces to this. -/
theorem val_natCast_eq {n : ℕ} (h : n < 2 ^ 24) : ((n : ℕ) : ZMod p).val = n := by
  have := Fact.out (p := 2 ^ 24 < p)
  exact ZMod.val_natCast_of_lt (by omega)

private theorem val_natCast_byte {n : ℕ} (h : n < 2 ^ 8) : (n : ZMod p).val = n :=
  val_natCast_eq (n := n) (p := p) (by omega)

/-- The small opcode-selector literals the Byte channel's first cell carries. -/
theorem val_ofNat_small {n : ℕ} (h : n < 2 ^ 24) [n.AtLeastTwo] :
    (OfNat.ofNat n : ZMod p).val = n := by
  rw [← Nat.cast_ofNat (R := ZMod p) (n := n)]
  exact val_natCast_eq h

omit [Fact (2 ^ 24 < p)] in
/-- `ZMod.val` of the field's zero. Restated locally so the cell rewrites below can name it in a
`simp only` set without pulling in `NeZero` side conditions. -/
theorem val_zero_zmod : (0 : ZMod p).val = 0 := by simp

theorem val_one_zmod : (1 : ZMod p).val = 1 := by
  have := Fact.out (p := 2 ^ 24 < p)
  have : Fact (1 < p) := ⟨by omega⟩
  exact ZMod.val_one p

/-- The derived boolean cells (`MSB`'s high bit, `LTU`'s comparison result) are field bits, and
their `val` is the corresponding natural bit. -/
theorem val_ite_bit (c : Prop) [Decidable c] :
    (if c then (1 : ZMod p) else 0).val = if c then 1 else 0 := by
  split
  · exact val_one_zmod
  · exact val_zero_zmod

/-! ## `U8Range` -/

/-- The access one `U8Range` occurrence contributes. -/
@[expose] def u8RangeAccess (e : TraceGen.ByteEntry) : LookupAccess :=
  (InteractionKind.Byte, "SP1Byte", [3, 0, e.b, e.c], (e.multiplicity : ℤ))

theorem u8Range_traceTable_actualAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (ByteChip.U8Range.component (p := p)).circuit.name (size (ByteChip.U8Range.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray)
    (hwf : ∀ e ∈ entries, e.WellFormed) :
    tableCleanAccesses (Table.build (ByteChip.U8Range.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e => actualProviderAccess (p := p) (u8RangeAccess e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (ByteChip.U8Range.component (p := p)) entries
    ByteChip.PairInputs.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [u8Range_buildRow_cleanAccesses]
  simp only [actualProviderAccess, withFieldMultiplicity, u8RangeAccess,
    ByteChip.PairInputs.ofEntry,
    val_ofNat_small (p := p) (n := 3) (by norm_num), val_zero_zmod,
    val_natCast_byte (p := p) (hwf e he).1, val_natCast_byte (p := p) (hwf e he).2]

/-- **The `U8Range` provider table's ledger is exactly its occurrence list.** -/
theorem u8Range_traceTable_cleanAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hwf : ∀ e ∈ entries, e.WellFormed)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (ByteChip.U8Range.component (p := p)).circuit.name (size (ByteChip.U8Range.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (ByteChip.U8Range.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map u8RangeAccess :=
  (u8Range_traceTable_actualAccesses entries data hint bounded consistent hwf).trans
    (map_actualProviderAccess_eq (p := p) u8RangeAccess TraceGen.ByteEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

/-! ## `MSB` -/

/-- The access one `MSB` occurrence contributes: the high bit `MSB` derives in-circuit is the second cell, and the provider
computes it, so it is not part of the occurrence the consumer names. -/
@[expose] def msbAccess (e : TraceGen.ByteEntry) : LookupAccess :=
  (InteractionKind.Byte, "SP1Byte", [5, if 128 ≤ e.b then 1 else 0, e.b, 0], (e.multiplicity : ℤ))

theorem msb_traceTable_actualAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (ByteChip.MSB.component (p := p)).circuit.name (size (ByteChip.MSB.component (p := p)).Input) =
      ((ByteChip.MSB.traceInputs entries).map toElements).toArray)
    (hwf : ∀ e ∈ entries, e.WellFormed) :
    tableCleanAccesses (Table.build (ByteChip.MSB.component (p := p))
        (ByteChip.MSB.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e => actualProviderAccess (p := p) (msbAccess e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (ByteChip.MSB.component (p := p)) entries
    ByteChip.MSB.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [msb_buildRow_cleanAccesses _ _ _ (val_natCast_lt (hwf e he).1 (by norm_num))]
  simp only [actualProviderAccess, withFieldMultiplicity, msbAccess, ByteChip.MSB.ofEntry,
    val_ofNat_small (p := p) (n := 5) (by norm_num), val_ite_bit, val_zero_zmod,
    val_natCast_byte (p := p) (hwf e he).1]

/-- **The `MSB` provider table's ledger is exactly its occurrence list.** -/
theorem msb_traceTable_cleanAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hwf : ∀ e ∈ entries, e.WellFormed)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (ByteChip.MSB.component (p := p)).circuit.name (size (ByteChip.MSB.component (p := p)).Input) =
      ((ByteChip.MSB.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (ByteChip.MSB.component (p := p))
        (ByteChip.MSB.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map msbAccess :=
  (msb_traceTable_actualAccesses entries data hint bounded consistent hwf).trans
    (map_actualProviderAccess_eq (p := p) msbAccess TraceGen.ByteEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

/-! ## `AndByte` -/

/-- The access one `AndByte` occurrence contributes: the bitwise AND is the second cell, and the provider
computes it, so it is not part of the occurrence the consumer names. -/
@[expose] def andAccess (e : TraceGen.ByteEntry) : LookupAccess :=
  (InteractionKind.Byte, "SP1Byte", [0, e.b &&& e.c, e.b, e.c], (e.multiplicity : ℤ))

theorem and_traceTable_actualAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (ByteChip.AndByte.component (p := p)).circuit.name (size (ByteChip.AndByte.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray)
    (hwf : ∀ e ∈ entries, e.WellFormed) :
    tableCleanAccesses (Table.build (ByteChip.AndByte.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e => actualProviderAccess (p := p) (andAccess e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (ByteChip.AndByte.component (p := p)) entries
    ByteChip.PairInputs.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [and_buildRow_cleanAccesses (ByteChip.PairInputs.ofEntry e) data hint
    (ByteChip.PairInputs.byteBounds_of_entry (p := p) (hwf e he))]
  simp only [actualProviderAccess, withFieldMultiplicity, andAccess, ByteChip.PairInputs.ofEntry,
    val_zero_zmod,
    val_natCast_byte (p := p) (hwf e he).1, val_natCast_byte (p := p) (hwf e he).2]

/-- **The `AndByte` provider table's ledger is exactly its occurrence list.** -/
theorem and_traceTable_cleanAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hwf : ∀ e ∈ entries, e.WellFormed)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (ByteChip.AndByte.component (p := p)).circuit.name (size (ByteChip.AndByte.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (ByteChip.AndByte.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map andAccess :=
  (and_traceTable_actualAccesses entries data hint bounded consistent hwf).trans
    (map_actualProviderAccess_eq (p := p) andAccess TraceGen.ByteEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

/-! ## `OrByte` -/

/-- The access one `OrByte` occurrence contributes: the bitwise OR is the second cell, and the provider
computes it, so it is not part of the occurrence the consumer names. -/
@[expose] def orAccess (e : TraceGen.ByteEntry) : LookupAccess :=
  (InteractionKind.Byte, "SP1Byte", [1, e.b ||| e.c, e.b, e.c], (e.multiplicity : ℤ))

theorem or_traceTable_actualAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (ByteChip.OrByte.component (p := p)).circuit.name (size (ByteChip.OrByte.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray)
    (hwf : ∀ e ∈ entries, e.WellFormed) :
    tableCleanAccesses (Table.build (ByteChip.OrByte.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e => actualProviderAccess (p := p) (orAccess e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (ByteChip.OrByte.component (p := p)) entries
    ByteChip.PairInputs.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [or_buildRow_cleanAccesses (ByteChip.PairInputs.ofEntry e) data hint
    (ByteChip.PairInputs.byteBounds_of_entry (p := p) (hwf e he))]
  simp only [actualProviderAccess, withFieldMultiplicity, orAccess, ByteChip.PairInputs.ofEntry,
    val_one_zmod,
    val_natCast_byte (p := p) (hwf e he).1, val_natCast_byte (p := p) (hwf e he).2]

/-- **The `OrByte` provider table's ledger is exactly its occurrence list.** -/
theorem or_traceTable_cleanAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hwf : ∀ e ∈ entries, e.WellFormed)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (ByteChip.OrByte.component (p := p)).circuit.name (size (ByteChip.OrByte.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (ByteChip.OrByte.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map orAccess :=
  (or_traceTable_actualAccesses entries data hint bounded consistent hwf).trans
    (map_actualProviderAccess_eq (p := p) orAccess TraceGen.ByteEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

/-! ## `XorByte` -/

/-- The access one `XorByte` occurrence contributes: the bitwise XOR is the second cell, and the provider
computes it, so it is not part of the occurrence the consumer names. -/
@[expose] def xorAccess (e : TraceGen.ByteEntry) : LookupAccess :=
  (InteractionKind.Byte, "SP1Byte", [2, e.b ^^^ e.c, e.b, e.c], (e.multiplicity : ℤ))

theorem xor_traceTable_actualAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (ByteChip.XorByte.component (p := p)).circuit.name (size (ByteChip.XorByte.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray)
    (hwf : ∀ e ∈ entries, e.WellFormed) :
    tableCleanAccesses (Table.build (ByteChip.XorByte.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e => actualProviderAccess (p := p) (xorAccess e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (ByteChip.XorByte.component (p := p)) entries
    ByteChip.PairInputs.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [xor_buildRow_cleanAccesses (ByteChip.PairInputs.ofEntry e) data hint
    (ByteChip.PairInputs.byteBounds_of_entry (p := p) (hwf e he))]
  simp only [actualProviderAccess, withFieldMultiplicity, xorAccess, ByteChip.PairInputs.ofEntry,
    val_ofNat_small (p := p) (n := 2) (by norm_num),
    val_natCast_byte (p := p) (hwf e he).1, val_natCast_byte (p := p) (hwf e he).2]

/-- **The `XorByte` provider table's ledger is exactly its occurrence list.** -/
theorem xor_traceTable_cleanAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hwf : ∀ e ∈ entries, e.WellFormed)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (ByteChip.XorByte.component (p := p)).circuit.name (size (ByteChip.XorByte.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (ByteChip.XorByte.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map xorAccess :=
  (xor_traceTable_actualAccesses entries data hint bounded consistent hwf).trans
    (map_actualProviderAccess_eq (p := p) xorAccess TraceGen.ByteEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

/-! ## `Ltu` -/

/-- The access one `Ltu` occurrence contributes: the unsigned comparison is the second cell, and the provider
computes it, so it is not part of the occurrence the consumer names. -/
@[expose] def ltuAccess (e : TraceGen.ByteEntry) : LookupAccess :=
  (InteractionKind.Byte, "SP1Byte", [4, if e.b < e.c then 1 else 0, e.b, e.c], (e.multiplicity : ℤ))

theorem ltu_traceTable_actualAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (ByteChip.Ltu.component (p := p)).circuit.name (size (ByteChip.Ltu.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray)
    (hwf : ∀ e ∈ entries, e.WellFormed) :
    tableCleanAccesses (Table.build (ByteChip.Ltu.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e => actualProviderAccess (p := p) (ltuAccess e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (ByteChip.Ltu.component (p := p)) entries
    ByteChip.PairInputs.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [ltu_buildRow_cleanAccesses (ByteChip.PairInputs.ofEntry e) data hint
    (ByteChip.PairInputs.byteBounds_of_entry (p := p) (hwf e he))]
  simp only [actualProviderAccess, withFieldMultiplicity, ltuAccess, ByteChip.PairInputs.ofEntry,
    val_ofNat_small (p := p) (n := 4) (by norm_num), val_ite_bit,
    val_natCast_byte (p := p) (hwf e he).1, val_natCast_byte (p := p) (hwf e he).2]

/-- **The `Ltu` provider table's ledger is exactly its occurrence list.** -/
theorem ltu_traceTable_cleanAccesses (entries : List TraceGen.ByteEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hwf : ∀ e ∈ entries, e.WellFormed)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (ByteChip.Ltu.component (p := p)).circuit.name (size (ByteChip.Ltu.component (p := p)).Input) =
      ((ByteChip.PairInputs.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (ByteChip.Ltu.component (p := p))
        (ByteChip.PairInputs.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map ltuAccess :=
  (ltu_traceTable_actualAccesses entries data hint bounded consistent hwf).trans
    (map_actualProviderAccess_eq (p := p) ltuAccess TraceGen.ByteEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

/-! ## `Range` -/

/-- The access one range occurrence at `width` contributes. The width itself is a key cell: SP1's
byte table serves all seventeen widths through one channel, so the width is what separates them. -/
@[expose] def rangeAccess (width : RangeChip.Width) (e : TraceGen.RangeEntry) : LookupAccess :=
  (InteractionKind.Byte, "SP1Byte", [6, e.a, width.val, 0], (e.multiplicity : ℤ))

theorem range_traceTable_actualAccesses (width : RangeChip.Width)
    (entries : List TraceGen.RangeEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (RangeChip.componentFor (p := p) width).circuit.name (size (RangeChip.componentFor (p := p) width).Input) =
      ((RangeChip.traceInputs entries).map toElements).toArray)
    (hwf : ∀ e ∈ entries, e.WellFormed width.val) :
    tableCleanAccesses (Table.build (RangeChip.componentFor (p := p) width)
        (RangeChip.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e =>
        actualProviderAccess (p := p) (rangeAccess width e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (RangeChip.componentFor (p := p) width) entries
    RangeChip.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [range_buildRow_cleanAccesses]
  have ha : e.a < 2 ^ 24 := by
    have hlt : e.a < 2 ^ width.val := hwf e he
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [actualProviderAccess, withFieldMultiplicity, rangeAccess, RangeChip.ofEntry,
    val_ofNat_small (p := p) (n := 6) (by norm_num), val_zero_zmod,
    val_natCast_eq (p := p) ha,
    val_natCast_eq (p := p) (by omega : width.val < 2 ^ 24)]

/-- **The `Range` provider table at one width has exactly its occurrence list as its ledger.** -/
theorem range_traceTable_cleanAccesses (width : RangeChip.Width)
    (entries : List TraceGen.RangeEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hwf : ∀ e ∈ entries, e.WellFormed width.val)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (RangeChip.componentFor (p := p) width).circuit.name (size (RangeChip.componentFor (p := p) width).Input) =
      ((RangeChip.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (RangeChip.componentFor (p := p) width)
        (RangeChip.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map (rangeAccess width) :=
  (range_traceTable_actualAccesses width entries data hint bounded consistent hwf).trans
    (map_actualProviderAccess_eq (p := p) (rangeAccess width) TraceGen.RangeEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

/-! ## `Program` -/

/-- What a ROM entry's *key* cells need for the Program table's ledger to be its occurrence list.

The provider circuit range-checks the three pc limbs and the `op_a_0` flag, and the builder limbs
`opB`/`opC` by construction — so those cells round-trip through `ZMod.val` for free. `opcode`,
`opA`, `opA0`, `immB` and `immC` it passes straight through, so their round trip is a
trace-generator obligation and is stated here rather than assumed silently. -/
@[expose] def RomKeyFits (e : TraceGen.RomEntry) : Prop :=
  e.opcode < 2 ^ 24 ∧ e.opA < 2 ^ 24 ∧ e.opA0 < 2 ^ 24 ∧ e.immB < 2 ^ 24 ∧ e.immC < 2 ^ 24

/-- The access one committed ROM entry contributes: its fetch address as three 16-bit limbs, the
decoded operands (the two 64-bit slots limbed exactly as the fetch message carries them), the three
flags, and its explicit fetch count. -/
@[expose] def programEntryAccess (e : TraceGen.RomEntry) : LookupAccess :=
  (InteractionKind.Program, "SP1Program",
    [e.pc % 2 ^ 16, e.pc / 2 ^ 16 % 2 ^ 16, e.pc / 2 ^ 32 % 2 ^ 16, e.opcode, e.opA,
      e.opB % 2 ^ 16, e.opB / 2 ^ 16 % 2 ^ 16, e.opB / 2 ^ 32 % 2 ^ 16, e.opB / 2 ^ 48 % 2 ^ 16,
      e.opC % 2 ^ 16, e.opC / 2 ^ 16 % 2 ^ 16, e.opC / 2 ^ 32 % 2 ^ 16, e.opC / 2 ^ 48 % 2 ^ 16,
      e.opA0, e.immB, e.immC],
    (e.multiplicity : ℤ))

theorem program_traceTable_actualAccesses (entries : List TraceGen.RomEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (consistent : data.tables (ProgramProviderChip.component (p := p)).circuit.name (size (ProgramProviderChip.component (p := p)).Input) =
      ((ProgramProviderChip.traceInputs entries).map toElements).toArray)
    (hfit : ∀ e ∈ entries, RomKeyFits e) :
    tableCleanAccesses (Table.build (ProgramProviderChip.component (p := p))
        (ProgramProviderChip.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map fun e =>
        actualProviderAccess (p := p) (programEntryAccess e) e.multiplicity := by
  refine tableCleanAccesses_build_map_singleton (ProgramProviderChip.component (p := p)) entries
    ProgramProviderChip.ofEntry _ data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent (fun e he => ?_)
  rw [program_buildRow_cleanAccesses]
  obtain ⟨hop, hopa, hopa0, himmb, himmc⟩ := hfit e he
  simp only [actualProviderAccess, withFieldMultiplicity, programRowAccess, programEntryAccess,
    ProgramProviderChip.ofEntry, TraceGen.wordOfNat_zero, TraceGen.wordOfNat_one,
    TraceGen.wordOfNat_two, TraceGen.wordOfNat_three,
    val_natCast_eq (p := p) (by omega : e.pc % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.pc / 2 ^ 16 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.pc / 2 ^ 32 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opB % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opB / 2 ^ 16 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opB / 2 ^ 32 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opB / 2 ^ 48 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opC % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opC / 2 ^ 16 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opC / 2 ^ 32 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) (by omega : e.opC / 2 ^ 48 % 2 ^ 16 < 2 ^ 24),
    val_natCast_eq (p := p) hop, val_natCast_eq (p := p) hopa,
    val_natCast_eq (p := p) hopa0, val_natCast_eq (p := p) himmb,
    val_natCast_eq (p := p) himmc]

/-- **The `Program` provider table's ledger is exactly its committed-entry list.** -/
theorem program_traceTable_cleanAccesses (entries : List TraceGen.RomEntry)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : entries.length ≤ UInt64.size)
    (hfit : ∀ e ∈ entries, RomKeyFits e)
    (hmult : ∀ e ∈ entries, e.MultiplicityFits p)
    (consistent : data.tables (ProgramProviderChip.component (p := p)).circuit.name (size (ProgramProviderChip.component (p := p)).Input) =
      ((ProgramProviderChip.traceInputs entries).map toElements).toArray) :
    tableCleanAccesses (Table.build (ProgramProviderChip.component (p := p))
        (ProgramProviderChip.traceInputs entries) data hint (by exact (List.length_map _).le.trans bounded) (by trivial) consistent) =
      entries.map programEntryAccess :=
  (program_traceTable_actualAccesses entries data hint bounded consistent hfit).trans
    (map_actualProviderAccess_eq (p := p) programEntryAccess TraceGen.RomEntry.multiplicity
      fun e he => e.signedVal_multiplicity (hmult e he))

end SP1Clean.Soundness
