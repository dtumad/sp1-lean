module

public import SP1Clean.Export.SpatialHostResourceBounds
public import SP1Clean.Proofs.Completeness.CumulativeHostTables
public import SP1Clean.Export.CheckedLedger

/-! # Compiling both host charges on the 121 authentic spatial source tables

The original dispatcher and HINT_READ header supply the entire input data. The merged
demand table is padded once, and Clean rebinds both resource tables to the same final
data as every original slot.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat CumulativeBudget WitnessGeneration
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context) (w : EnsembleWitness (base ctx))

/-- Source-cell facts obtained from the original mixed execution before installing the two public counters. -/
structure CompilerInputs : Prop where
  readHeight : (readWork ctx w).length ≤ 2^16
  hintHeight : (hintWork ctx w).length ≤ 2^16
  readLimbs : ∀ r ∈ readWork ctx w, r.2 = 1 → Address.Bounded r.1.2
  hintLimbs : ∀ r ∈ hintWork ctx w, r.2 = 1 → Address.Bounded r.1.2
  readWidth : activeReads (readWork ctx w) < 2^48
  hintWidth : activeReads (hintWork ctx w) < 2^48
  readLimit : activeReads (readWork ctx w) ≤ ctx.limits.readBytes
  hintLimit : activeReads (hintWork ctx w) ≤ ctx.limits.writeBytes / 8

private theorem work_eq (other : EnsembleWitness (base ctx))
    (readRows : ((dispatchSlot ctx).table w).table = ((dispatchSlot ctx).table other).table)
    (hintRows : ((hintSlot ctx).table w).table = ((hintSlot ctx).table other).table) :
    readWork ctx w = readWork ctx other ∧ hintWork ctx w = hintWork ctx other := by
  simp only [readWork,CumulativeInstallation.readSource,CumulativeInstallation.sourceRows,hintWork,
    Table.environment,valueFromOffset_fromArray,readRows,hintRows,and_self]

/-- The compiler uses only the physical source arrays. Fresh canonical Byte provider data
can be installed before appending either resource table. -/
theorem CompilerInputs.of_rows {ctx : InstalledAssembly.Context} {w other : EnsembleWitness (base ctx)} (h : CompilerInputs ctx w)
    (readRows : ((dispatchSlot ctx).table w).table = ((dispatchSlot ctx).table other).table)
    (hintRows : ((hintSlot ctx).table w).table = ((hintSlot ctx).table other).table) : CompilerInputs ctx other := by
  obtain ⟨r,k⟩ := work_eq ctx w other readRows hintRows
  exact ⟨r ▸ h.readHeight,k ▸ h.hintHeight,r ▸ h.readLimbs,k ▸ h.hintLimbs,r ▸ h.readWidth,k ▸ h.hintWidth,r ▸ h.readLimit,k ▸ h.hintLimit⟩

/-- The usual combined, power-of-two demand height on active receipts from both actual source tables. -/
@[expose] def additionHeight : ℕ := demandHeight ((sourceStamps (readWork ctx w)).length + (sourceStamps (hintWork ctx w)).length)

theorem additionHeight_le (h : CompilerInputs ctx w) : additionHeight ctx w ≤ 2^17 := by
  have bound (xs : List (Source SP1Prime)) : (sourceStamps xs).length ≤ xs.length := (List.length_map ..).le.trans (List.length_filter_le ..)
  have a := (bound _).trans h.readHeight
  have b := (bound _).trans h.hintHeight
  exact demandHeight_le_pow (by omega)

private def suffixAtHeight (fit : additionHeight ctx w ≤ UInt64.size) : List (Table SP1Field) :=
  [hostAdditionTable (names ctx) (sourceStamps (readWork ctx w)) (sourceStamps (hintWork ctx w)) w.data fit,
   terminalTable (names ctx) (limits ctx) #v[activeReads (readWork ctx w),activeReads (hintWork ctx w)] (by decide) w.data]

/-- Canonical arithmetic rows from the installed source inventory. -/
def suffix (h : CompilerInputs ctx w) : List (Table SP1Field) :=
  suffixAtHeight ctx w ((additionHeight_le ctx w h).trans (by decide))

/-- The first new table has precisely the padded height of the source additions. -/
theorem suffix_addition_height (h : CompilerInputs ctx w) :
    ((suffix ctx w h).map Table.length)[0]? = some (additionHeight ctx w) := by
  let reads := CumulativeBudget.sourceStamps (readWork ctx w)
  let writes := CumulativeBudget.sourceStamps (hintWork ctx w)
  refine congrArg some ?_
  exact (Table.ofInputs_length (CumulativeBudget.additionComponent (p := SP1Prime) (names ctx))
    (CumulativeBudget.hostAdditionRows reads writes) w.data
    ((CumulativeBudget.hostAdditionRows_length reads writes).trans_le ((additionHeight_le ctx w h).trans (by decide)))
    (fun _ => trivial)).trans (CumulativeBudget.hostAdditionRows_length reads writes)

private theorem suffix_components (h : CompilerInputs ctx w) :
    (suffix ctx w h).map Table.component = CumulativeInstallation.extra (base ctx) (limits ctx) (by decide) := rfl

private def installed : EnsembleWitness (sources ctx) :=
  (retained ctx).symm.transport ((CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).symm.transport w)

/-- Both shared counter tables follow the two authenticated source decorations on the actual witness. -/
def compile (h : CompilerInputs ctx w) : EnsembleWitness (assembly ctx) :=
  (appended ctx).extend (installed ctx w) (suffix ctx w h) (suffix_components ctx w h)

/-- Read both authenticated physical charge sources and build their joint addition and terminal
tables. The check is precisely the combined table's backend height. -/
def compile? : Option (EnsembleWitness (assembly ctx)) :=
  if fit : additionHeight ctx w ≤ UInt64.size then
    some ((appended ctx).extend (installed ctx w) (suffixAtHeight ctx w fit) rfl)
  else none

/-- The physical allocator returns exactly the certified two-resource witness. -/
theorem compile?_of_inputs (h : CompilerInputs ctx w) : compile? ctx w = some (compile ctx w h) := by
  unfold compile?
  exact dite_eq_left ((additionHeight_le ctx w h).trans (by decide))

theorem compile_header (h : CompilerInputs ctx w) : (compile ctx w h).publicInput = w.publicInput := by
  rw [compile,Ensemble.AppendedTables.extend_publicInput,installed,Ensemble.SameRows.publicInput,Ensemble.SameRows.publicInput]

theorem compile_arrays (h : CompilerInputs ctx w) : (compile ctx w h).tables.map Table.table = w.tables.map Table.table ++ (suffix ctx w h).map Table.table := by
  rw [compile,Ensemble.AppendedTables.extend_arrays,installed,Ensemble.SameRows.arrays,Ensemble.SameRows.arrays]

/-- Every earlier registered ledger is preserved in full physical order. -/
theorem compile_prior (h : CompilerInputs ctx w) (ch : RawChannel SP1Field) (old : ch ∈ (base ctx).channels) :
    (compile ctx w h).interactionsWith ch = w.interactionsWith ch := by
  have silent : (suffix ctx w h).flatMap (·.interactionsWith ch) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t member
    apply t.interactionsWith_nil_of_channel_not_mem
    apply CumulativeInstallation.suffix_silent (base ctx) (limits := limits ctx) (fits := by decide) ch old t.component
    rw [← suffix_components ctx w h]
    exact List.mem_map_of_mem member
  rw [compile,Ensemble.AppendedTables.extend_ledger,silent,List.append_nil,installed,
    (retained ctx).symm.ledger _ ch (CumulativeInstallation.old_distinct (base ctx) ch old).1,
    (CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).symm.ledger _ ch old]

attribute [local irreducible] withEventCounter SpatialReads.assembly NativeShard.assembly installed

private theorem roundtrip :
    let old := sourceBase ctx (installed ctx w)
    readWork ctx old = readWork ctx w ∧ hintWork ctx old = hintWork ctx w := by
  have arrays : (sourceBase ctx (installed ctx w)).tables.map Table.table = w.tables.map Table.table := by
    rw [sourceBase,Ensemble.SameRows.arrays,Ensemble.SameRows.arrays,installed,Ensemble.SameRows.arrays,Ensemble.SameRows.arrays]
  have rows {c : Component SP1Field} (slot : TableSlot (base ctx).tables c) :
      (slot.table (sourceBase ctx (installed ctx w))).table = (slot.table w).table := by
    have selected := List.getElem_of_eq arrays (i := slot.index.val) (by
      rw [List.length_map,← EnsembleWitness.same_length]; exact slot.index.isLt)
    simpa only [TableSlot.table,List.getElem_map] using selected
  exact work_eq ctx _ w (rows (dispatchSlot ctx)) (rows (hintSlot ctx))

private theorem compiled_ledgers (h : CompilerInputs ctx w) :
    let rs := hostAdditionRows (sourceStamps (readWork ctx w)) (sourceStamps (hintWork ctx w))
    (compile ctx w h).interactionsWith (chargeChannel (names ctx)).toRaw = charged (names ctx) (hintWork ctx w ++ readWork ctx w) rs ∧
      (compile ctx w h).interactionsWith (stateChannel (names ctx)).toRaw =
        steps (names ctx) rs ++ (ends (names ctx) 0 (Address.ofNat (activeReads (readWork ctx w))) ++ ends (names ctx) 1 (Address.ofNat (activeReads (hintWork ctx w)))) := by
  let name := names ctx
  let limit := limits ctx
  let totals := #v[activeReads (readWork ctx w),activeReads (hintWork ctx w)]
  let last := terminalTable name limit totals (by decide) w.data
  let charge := chargeChannel (p := SP1Prime) name
  let state := stateChannel (p := SP1Prime) name
  have distinct := CumulativeInstallation.names_distinct (base ctx)
  have quiet : last.interactionsWith charge.toRaw = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    change charge.toRaw ∉ [state.toRaw,state.toRaw]
    have ne : charge.toRaw ≠ state.toRaw := fun eq => distinct (congrArg RawChannel.name eq)
    simp [ne]
  obtain ⟨debit,states⟩ := hostAdditionTable_ledgers name distinct (sourceStamps (readWork ctx w)) (sourceStamps (hintWork ctx w)) w.data ((additionHeight_le ctx w h).trans (by decide))
  have lastState := hostTerminal_ledger name ctx.limits.readBytes (ctx.limits.writeBytes / 8) (activeReads (readWork ctx w)) (activeReads (hintWork ctx w)) w.data
  dsimp only
  constructor
  · rw [compile,Ensemble.AppendedTables.extend_ledger,issued_ledger,(roundtrip ctx w).1,(roundtrip ctx w).2]
    simp only [suffix,suffixAtHeight,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [quiet,List.append_nil,debit]
    rfl
  · rw [compile,Ensemble.AppendedTables.extend_ledger,state_silent,List.nil_append]
    simp only [suffix,suffixAtHeight,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [states]
    exact congrArg (_ ++ ·) lastState

/-- Actual compiler assertions and both full signed ledgers on the one canonical witness,
using the combined demand height and every physical source occurrence. -/
theorem compile_checked (h : CompilerInputs ctx w) (checked : w.Constraints) :
    let whole := compile ctx w h
    let n := additionHeight ctx w
    whole.Constraints ∧
      CheckedLedger (whole.interactionsWith (chargeChannel (names ctx)).toRaw) ((hintWork ctx w).length + (readWork ctx w).length + n) ∧
      CheckedLedger (whole.interactionsWith (stateChannel (names ctx)).toRaw) (2*(n+2)) := by
  let reads := readWork ctx w
  let hints := hintWork ctx w
  let rs := hostAdditionRows (sourceStamps reads) (sourceStamps hints)
  let n := additionHeight ctx w
  let whole := compile ctx w h
  have readBits := CumulativeInstallation.source_bits (base ctx) (dispatchSlot ctx) w checked
  have writeBits := hint_bits ctx w checked
  have readWidth := (sourceStamps_sum reads).trans_lt h.readWidth
  have hintWidth := (sourceStamps_sum hints).trans_lt h.hintWidth
  have sum := host_funding (names ctx) reads hints readBits writeBits (keys ctx w).1 (keys ctx w).2 h.readLimbs h.hintLimbs h.readWidth h.hintWidth
  obtain ⟨raw₀,raw₁⟩ := compiled_ledgers ctx w h
  dsimp only
  constructor
  · apply Ensemble.AppendedTables.extend_constraints (appended ctx) (installed ctx w) (suffix ctx w h) (suffix_components ctx w h)
    · rw [(appended ctx).tables]
      have free : LookupFree (base ctx).tables := by
        unfold base withEventCounter
        exact ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)
      exact ((retained ctx).lookupFree ((CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).lookupFree free)).append
        (CumulativeInstallation.extra_lookupFree (base ctx) (limits ctx) (by decide))
    · unfold installed
      exact (retained ctx).symm.constraints _ ((CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).symm.constraints _ checked)
    · intro t member
      rcases List.mem_cons.mp member with rfl | tl
      · exact (hostAdditionTable_valid (names ctx) _ _ _ _ readWidth hintWidth).1
      · obtain rfl := List.mem_singleton.mp tl
        apply (terminalTable_valid _ _ _ _ w.data ?_ ?_).1
        · intro i; fin_cases i
          · exact h.readWidth
          · exact h.hintWidth
        · intro i; fin_cases i
          · exact h.readLimit
          · exact h.hintLimit
  · rw [raw₀,raw₁]
    have size : rs.length = n := hostAdditionRows_length ..
    have rc : (charged (names ctx) (hints ++ reads) rs).length = hints.length + reads.length + n := by simp only [charged,List.length_append,List.length_map,size]
    have sc : (steps (names ctx) rs ++ (ends (names ctx) 0 (Address.ofNat (activeReads reads)) ++ ends (names ctx) 1 (Address.ofNat (activeReads hints)))).length = 2*(n+2) := by
      simp only [steps,ends,List.length_append,List.length_flatMap,List.length_cons,List.length_nil,List.map_const',
        List.sum_replicate,Nat.nsmul_eq_mul,size]
      omega
    have height := additionHeight_le ctx w h
    have a := h.readHeight
    have b := h.hintHeight
    have bound : 2*(2^17+2) < SP1Prime := by decide
    exact ⟨CheckedLedger.of_size_lt rc (by dsimp only [n,hints,reads] at *; omega) sum.1,
      CheckedLedger.of_size_lt sc (by dsimp only [n] at *; omega) sum.2⟩

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
