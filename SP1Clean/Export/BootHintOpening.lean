module

public import SP1Clean.Export.BootRamLedger
public import SP1Clean.Export.PrivateHintProviders
import ToClean.Air.TableRefill
public import SP1Clean.Export.PrivateRegisterProvider

/-! # Bounded private hint publications in a complete boot proof

The public capacities determine one assignment for the FIFO and its three signed channels.
The native decoder restores all three original providers from their authenticated balances.
The outgoing RAM provider is reconstructed from sparse signed interval publications. The
register provider carries its 32 counts. The other 125 tables retain their registry order.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Machine Semantics Semantics.HintQueue FormalModel HostHintQueue PrivateSource
open NativeShard.SpatialReads.Payload
attribute [local irreducible] assembly

/-- All original node and suffix occurrences fit at their rounded public table heights. -/
@[expose] def hintCapacity (nodes bytes words : Nat) : Providers.Capacity :=
  ⟨nodes,bytes,2 ^ Nat.clog 2 nodes,words,2 ^ Nat.clog 2 (nodes+1)⟩

private inductive Part where
  | node | word | registers | ram | suffix | other (i : Fin 125)

private def Part.index : Part → Fin 130
  | .node => 86
  | .word => 87
  | .registers => 96
  | .ram => 97
  | .suffix => 123
  | .other i => ⟨if i.val < 86 then i.val else if i.val < 94 then i.val+2 else if i.val < 119 then i.val+4 else i.val+5,by
      have := i.isLt
      split_ifs <;> omega⟩

private def part (i : Fin 130) : Part :=
  if h : i.val < 86 then .other ⟨i.val,by omega⟩
  else if i.val = 86 then .node
  else if i.val = 87 then .word
  else if h : i.val < 96 then .other ⟨i.val-2,by omega⟩
  else if i.val = 96 then .registers
  else if i.val = 97 then .ram
  else if h : i.val < 123 then .other ⟨i.val-4,by omega⟩
  else if i.val = 123 then .suffix
  else .other ⟨i.val-5,by have := i.isLt; omega⟩

private theorem index_part (i : Fin 130) : (part i).index = i := by
  apply Fin.ext
  unfold part
  split_ifs <;> simp only [Part.index] <;> (repeat' split) <;> omega

private def collect {A : Type*} (f : Fin 130 → A) : Vector A 125 :=
  Vector.ofFn fun j => f (.other j : Part).index

private def Part.choose {A : Type*} (node word regs ram suffix : A) (other : Fin 125 → A) : Part → A
  | .node => node
  | .word => word
  | .registers => regs
  | .ram => ram
  | .suffix => suffix
  | .other j => other j

private theorem tableCount {c : BootClaim} (w : Witness c) : w.rows.tables.length = 130 :=
  w.rows.same_length.symm.trans (table_count _)

private def Witness.tableAt {c : BootClaim} (w : Witness c) (i : Fin 130) : Table SP1Field :=
  w.rows.tables[i.val]'(by rw [tableCount w]; exact i.isLt)

/-- Read the node, word and suffix tables from their registered slots. -/
@[expose] def Witness.hintTables {c : BootClaim} (w : Witness c) : Providers.Tables :=
  let ctx := context c w.hints w.target
  ⟨(hintNodeSlot ctx).table w.rows, (hintSourceSlot ctx).table w.rows,
    (hintSuffixSlot ctx).table w.rows⟩

private theorem installed {c : BootClaim} (w : Witness c) :
    w.hintTables.Installed (c.publicInputs.hints ++ w.hints) :=
  ⟨(hintNodeSlot _).table_component w.rows,(hintSourceSlot _).table_component w.rows,(hintSuffixSlot _).table_component w.rows⟩

private theorem tableFits {c : BootClaim} (w : Witness c) {n b k : Nat}
    (room : Fits n b (c.publicInputs.hints ++ w.hints)) (space : w.hintTables.words.length ≤ k)
    (range : InRange (c.publicInputs.hints ++ w.hints)) : w.hintTables.Fits (hintCapacity n b k) := by
  let xs := c.publicInputs.hints ++ w.hints
  have widths : HintNodeOccupancy.SourceEncodable xs := by change xs.length + (xs.map List.length).sum < 2^48 at range; exact ⟨by omega,by omega⟩
  have nodes := (Providers.nodeProvider xs).height (installed w).1
  have suffixes := (Providers.suffixProvider xs).height (installed w).2.2
  have nodeSize : (sourceTable (p := SP1Prime) xs).length = xs.length := by
    simp only [sourceTable,StaticTable.ofRows,sourceRows,ite_eq_left widths.1,List.length_ofFn,ofList_size]
  have suffixSize : (HintNodeOccupancy.sourceTable (p := SP1Prime) xs).length = xs.length+1 := by
    simp [HintNodeOccupancy.sourceTable,StaticTable.ofRows,HintNodeOccupancy.sourceRows_eq_suffixes widths]
  refine ⟨nodes.le.trans ?_,space,suffixes.le.trans ?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 (nodeSize.le.trans room.1))
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 (suffixSize.le.trans (Nat.succ_le_succ room.1)))

/-- Private source fields and all remaining native arrays for a bounded boot claim. -/
structure HintOpening (nodes bytes count : Nat) where
  /-- The shared FIFO and all three fixed-capacity publication batches. -/
  source : Providers.Opening (hintCapacity nodes bytes count) SP1Field
  /-- Outgoing private fields and changed RAM words over the public image. -/
  endpoint : BootClaim.TargetOpening
  /-- Multiplicity column of the 32 outgoing register membership rows. -/
  registerCounts : Vector SP1Field 32
  /-- Signed interval publications on the outgoing RAM membership channel. -/
  ramPorts : List BootRamLedger.Port
  /-- Physical arrays other than the five reconstructed providers, in registry order. -/
  remaining : Vector (List (Array SP1Field)) 125

namespace HintOpening
variable {n b k : Nat}

/-- The external FIFO suffix following the public input buffers. -/
@[expose] def suffix (h : HintOpening n b k) (c : BootClaim) :=
  (PrivateSource.hints h.source.fifo.1).drop c.publicInputs.hints.length

/-- Complete native cells of the outgoing register reader at registry position 94. -/
@[expose] def registerReaderCells (h : HintOpening n b k) : List (Array SP1Field) := h.remaining[92]

/-- Physical lookup and guard cells of the outgoing RAM reader at registry position 95. -/
@[expose] def ramReaderCells (h : HintOpening n b k) : List (Array SP1Field) := h.remaining[93]

/-- All register words at the opened endpoint with their original signed multiplicities. -/
@[expose] def registerRows (h : HintOpening n b k) (c : BootClaim) : PrivateRegisterProvider.Rows SP1Field :=
  PrivateRegisterProvider.rows (h.endpoint.snapshot c).sail.memorySnapshot h.registerCounts

private def arrays (h : HintOpening n b k) (t : Providers.Tables) (rs : PrivateRegisterProvider.Rows SP1Field)
    (ram : Table SP1Field) : List (List (Array SP1Field)) :=
  let regs := PrivateRegisterProvider.cells rs
  List.ofFn fun i : Fin 130 => (part i).choose t.nodes.table t.words.table regs ram.table t.suffixes.table (fun j => h.remaining[j.val])

/-- Assemble the submitted residual cells with their five restored providers. -/
def restoredRows? (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) :=
  let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
  WitnessGeneration.assembleCells? (assembly ctx) ctx.header (h.arrays t rs ram)

private theorem cellsAt (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) {w} (built : h.restoredRows? c t rs ram = some w)
    (i : Fin 130) (inside : i.val < w.tables.length) :
      w.tables[i.val].table = (part i).choose t.nodes.table t.words.table (PrivateRegisterProvider.cells rs) ram.table
        t.suffixes.table (fun j => h.remaining[j.val]) := by
  have cells := ((WitnessGeneration.assembleCells?_eq_some_iff ..).mp built).2
  have same := congrArg (fun ts : List (List (Array SP1Field)) => ts[i.val]?) cells
  simpa only [arrays,List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some,List.getElem?_ofFn,
    dite_eq_left i.isLt,Option.some.injEq] using same

/-- Before the first reconstructed provider, positions in the submission and the
physical ensemble coincide. Restoration preserves all cells, including padding. -/
theorem restored_prefix_cells (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) {w} (built : h.restoredRows? c t rs ram = some w)
    (i : Fin 86) :
    (w.tables[i.val]'(by rw [← w.same_length,table_count]; omega)).table = h.remaining[i.val]'(by omega) := by
  simpa only [part,dite_eq_left i.isLt,Part.choose] using
    cellsAt h c t rs ram built ⟨i.val,by omega⟩ (by rw [← w.same_length,table_count]; omega)

/-- The structural assembler installs the three authenticated hint-provider cell arrays
at the native node, word and suffix slots. -/
theorem restored_hint_cells (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) {w}
    (built : h.restoredRows? c t rs ram = some w) :
    let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
    ((hintNodeSlot ctx).table w).table = t.nodes.table ∧
      ((hintSourceSlot ctx).table w).table = t.words.table ∧ ((hintSuffixSlot ctx).table w).table = t.suffixes.table := by
  intro ctx
  exact ⟨cellsAt h c t rs ram built 86 (by rw [← w.same_length,table_count]; decide),
    cellsAt h c t rs ram built 87 (by rw [← w.same_length,table_count]; decide),
    cellsAt h c t rs ram built 123 (by rw [← w.same_length,table_count]; decide)⟩

/-- The restored register publisher and reader are precisely the two submitted arrays. -/
theorem restored_register_cells (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) {w}
    (built : h.restoredRows? c t rs ram = some w) :
    let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
    ((targetMemorySlot ctx false).table w).table = PrivateRegisterProvider.cells rs ∧
      ((targetCheckSlot ctx false).table w).table = h.registerReaderCells := by
  intro ctx
  exact ⟨cellsAt h c t rs ram built 96 (by rw [← w.same_length,table_count]; decide),
    cellsAt h c t rs ram built 94 (by rw [← w.same_length,table_count]; decide)⟩

/-- The RAM bank and reader are precisely the cells submitted through the opening. -/
theorem restored_ram_cells (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables)
    (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) {w}
    (built : h.restoredRows? c t rs ram = some w) :
    let ctx := context c (h.suffix c) (h.endpoint.snapshot c)
    ((targetMemorySlot ctx true).table w).table = ram.table ∧
      ((targetCheckSlot ctx true).table w).table = h.ramReaderCells := by
  intro ctx
  exact ⟨cellsAt h c t rs ram built 97 (by rw [← w.same_length,table_count]; decide),
    cellsAt h c t rs ram built 95 (by rw [← w.same_length,table_count]; decide)⟩

/-- Check the sparse endpoint and run a verifier on the structurally assembled physical rows. -/
@[expose] def checkRestoredWith (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables) (rs : PrivateRegisterProvider.Rows SP1Field)
    (ram : Table SP1Field) (verify : EnsembleWitness (assembly (context c (h.suffix c) (h.endpoint.snapshot c))) → Bool) : Bool :=
  c.image.memorySnapshot.minimalPatch h.endpoint.entries && (h.restoredRows? c t rs ram).any verify

/-- Check the minimal endpoint, all rows and the native balances selected by name. -/
@[expose] def checkRestoredOn (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables) (rs : PrivateRegisterProvider.Rows SP1Field)
    (ram : Table SP1Field) (selected : String → Bool) : Bool :=
  h.checkRestoredWith c t rs ram (fun w => checkRowsOn c (h.suffix c) (h.endpoint.snapshot c) w selected)

/-- Check the residual boot rows with the authenticated providers installed at their original positions. -/
@[expose] def checkRestored (h : HintOpening n b k) (c : BootClaim) (t : Providers.Tables) (rs : PrivateRegisterProvider.Rows SP1Field) (ram : Table SP1Field) : Bool :=
  h.checkRestoredOn c t rs ram (fun _ => true)

/-- Materialize the three shared hint providers after their boot assertion passes. -/
@[expose] def hintTables (h : HintOpening n b k) (c : BootClaim)
    (ok : (Providers.bootCircuit (hintCapacity n b k) c.publicInputs.hints).Spec h.source) : Providers.Tables :=
  let range := ((Providers.bootCircuit_spec h.source _).mp ok).2.2
  h.source.realize ok.1 range (.empty SP1Field)

/-- A successful hint assertion constructs the constrained providers for the exact
public prefix and opened suffix installed by the verifier. -/
theorem hintTables_checked (h : HintOpening n b k) (c : BootClaim)
    (ok : (Providers.bootCircuit (hintCapacity n b k) c.publicInputs.hints).Spec h.source) :
    (h.hintTables c ok).Installed (c.publicInputs.hints ++ h.suffix c) ∧ (h.hintTables c ok).Checked := by
  have spec := (Providers.bootCircuit_spec h.source _).mp ok
  have checked := h.source.realize_checked ok.1 spec.2.2 (.empty SP1Field)
  obtain ⟨tail,allHints⟩ := spec.2.1
  have full : c.publicInputs.hints ++ h.suffix c = PrivateSource.hints h.source.fifo.1 := by
    simp [suffix, ← allHints]
  rw [full]
  exact ⟨checked.1,checked.2.1⟩

/-- Check the opened providers, minimal endpoint and complete native physical rows. -/
@[expose] def check (h : HintOpening n b k) (c : BootClaim) : Bool :=
  if ok : (Providers.bootCircuit (hintCapacity n b k) c.publicInputs.hints).Spec h.source then
    (BootRamLedger.restore? c h.endpoint h.ramPorts (.empty SP1Field)).any (h.checkRestored c (h.hintTables c ok) (h.registerRows c))
  else false

/-- Acceptance implies a boot execution with exactly the private suffix from these provider fields. -/
theorem sound (h : HintOpening n b k) (c : BootClaim) (ok : h.check c = true) : c.Executes (h.suffix c) := by
  unfold check at ok
  split at ok
  next =>
    rw [Option.any_eq_true] at ok
    obtain ⟨_,_,restored⟩ := ok
    have checked := (Bool.and_eq_true_iff.mp restored).2
    rw [Option.any_eq_true] at checked
    obtain ⟨_,_,checked⟩ := checked
    exact checkRows_sound checked
  next => contradiction

end HintOpening

private def Witness.registerCounts {c : BootClaim} (w : Witness c) : Vector SP1Field 32 := by
  let t := w.tableAt 96
  let member := TraceGen.MixedTargetMemory.targetMembers w.target.sail.memorySnapshot false
  have installed : t.component = member.component (TraceGen.MixedTargetMemory.targetMembers_fit _ false) :=
    (targetMemorySlot _ false).table_component w.rows
  have fixed := t.fixed_rows_match
  rw [installed] at fixed
  have height : t.length = member.height := fixed.1
  have len : member.length = 32 := w.target.sail.memorySnapshot.registerTable_length
  exact ⟨(StaticTable.payloadCounts RegisterSnapshotRow t.table).toArray,by
    simp only [StaticTable.payloadCounts,List.size_toArray,List.length_map]
    change t.length = 32
    rw [height,StaticTable.height,len]
    rfl⟩

/-- Extract every native occurrence of the three providers into fixed public allocations. -/
def OpenedWitness.toHintOpening {c : BootClaim} (opened : OpenedWitness c) (n b k : Nat) : HintOpening n b k :=
  let w := opened.native
  ⟨Providers.ofTables (hintCapacity n b k) (c.publicInputs.hints ++ w.hints) w.hintTables,
    opened.endpoint, w.registerCounts,
    BootRamLedger.ofWitness opened, collect fun i => (w.tableAt i).table⟩

/-- The hint encoding retains the submitted endpoint. -/
theorem OpenedWitness.toHintOpening_endpoint {c : BootClaim} (w : OpenedWitness c) (n b k : Nat) :
    (w.toHintOpening n b k).endpoint = w.endpoint := by rfl

/-- The RAM ports are the funded occurrences in the original physical table. -/
theorem OpenedWitness.toHintOpening_ramPorts {c : BootClaim} (w : OpenedWitness c) (n b k : Nat) :
    (w.toHintOpening n b k).ramPorts = BootRamLedger.ofWitness w := by rfl

/-- Encoding preserves every cell before the first reconstructed provider. -/
theorem OpenedWitness.prefix_cells {c : BootClaim} (w : OpenedWitness c) (n b k : Nat) (i : Fin 86) :
    (w.toHintOpening n b k).remaining[i.val]'(by omega) =
      (w.rows.tables[i.val]'(by rw [← w.rows.same_length,table_count]; omega)).table := by
  simp only [toHintOpening,collect,Vector.getElem_ofFn,Witness.tableAt,Part.index,ite_eq_left i.isLt]
  rfl

/-- The reader projection is the original physical table even before checking constraints. -/
theorem OpenedWitness.registerReaderCells {c : BootClaim} (opened : OpenedWitness c) (n b k : Nat) :
    (opened.toHintOpening n b k).registerReaderCells =
      ((targetCheckSlot (context c opened.hints opened.native.target) false).table opened.rows).table := by
  simp only [HintOpening.registerReaderCells,OpenedWitness.toHintOpening,collect,Vector.getElem_ofFn]
  rfl

/-- Compiling the opening retains the original target RAM reader, including its padding. -/
theorem OpenedWitness.ramReaderCells {c : BootClaim} (opened : OpenedWitness c) (n b k : Nat) :
    (opened.toHintOpening n b k).ramReaderCells =
      ((targetCheckSlot (context c opened.hints opened.native.target) true).table opened.rows).table := by
  simp only [HintOpening.ramReaderCells,OpenedWitness.toHintOpening,collect,Vector.getElem_ofFn]
  rfl

/-- The compact register publication restores every original cell at native position 96. -/
theorem OpenedWitness.registerRows_table {c : BootClaim} (opened : OpenedWitness c) (n b k : Nat) :
    PrivateRegisterProvider.cells ((opened.toHintOpening n b k).registerRows c) =
      ((targetMemorySlot (context c opened.hints opened.native.target) false).table opened.rows).table := by
  let w := opened.native
  let slot := targetMemorySlot (context c w.hints w.target) false
  change PrivateRegisterProvider.cells (PrivateRegisterProvider.rows w.target.sail.memorySnapshot w.registerCounts) = _
  rw [PrivateRegisterProvider.cells_rows]
  simp only [Witness.registerCounts,Vector.toList_mk]
  exact StaticTable.membershipCells_counts _ _ (slot.table w.rows) (slot.table_component w.rows)

private theorem replaceProvider {R : TypeMap} [ProvableType R] (p : StaticTable.PayloadProvider SP1Field R)
    {a b : Table SP1Field} (old : a.component = p.component) (new : b.component = p.component) (ok : b.Constraints)
    {cap : Nat} (ports : StaticTable.Ports R cap SP1Field)
    (prior : StaticTable.Funds p.channel ports a) (next : StaticTable.Funds p.channel ports b) : a.Replacement b := by
  refine ⟨new.trans old.symm,(p.height new).trans (p.height old).symm,ok,?_⟩
  intro ch key
  by_cases used : ch = p.channel.toRaw
  · exact used ▸ (next key).symm.trans (prior key)
  · rw [p.silent new used,p.silent old used]

/-- Honest extraction and reconstruction preserve the entire boot claim and event tape within
the allocation. The 125 residual tables keep their original cells and physical heights. -/
theorem OpenedWitness.toHintOpening_checked {c : BootClaim} (opened : OpenedWitness c)
    (minimal : c.image.memorySnapshot.minimalPatch opened.endpoint.entries = true) (checked : opened.native.check = true)
    {n b k : Nat} (room : Fits n b (c.publicInputs.hints ++ opened.hints))
    (space : ((hintSourceSlot (context c opened.hints (opened.endpoint.snapshot c))).table opened.rows).length ≤ k)
    (range : InRange (c.publicInputs.hints ++ opened.hints)) : (opened.toHintOpening n b k).check c = true := by
  let w := opened.native
  change w.check = true at checked
  let xs := c.publicInputs.hints ++ w.hints
  let ctx := context c w.hints w.target
  let h := opened.toHintOpening n b k
  obtain ⟨ram,decodedRam,replacesRam⟩ := BootRamLedger.ofWitness_checked opened checked (.empty SP1Field)
  change BootRamLedger.restore? c h.endpoint h.ramPorts (.empty SP1Field) = some ram at decodedRam
  simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff] at checked
  obtain ⟨⟨observed,header⟩,execution⟩ := checked
  obtain ⟨heights,valid,balanced,path⟩ := (checkExecution_iff ctx w.rows w.events).mp execution
  have ready : w.hintTables.Checked := ⟨(hintNodeSlot ctx).table_constraints w.rows valid,
    (hintSourceSlot ctx).table_constraints w.rows valid,(hintSuffixSlot ctx).table_constraints w.rows valid⟩
  obtain ⟨decoded,ok,prior⟩ := Providers.ofTables_checked w.hintTables (installed w) ready (tableFits w room space range) room range
  change PrivateSource.hints h.source.fifo.1 = xs at decoded
  change (Providers.circuit (hintCapacity n b k)).Spec h.source at ok
  change h.source.Funds w.hintTables at prior
  have inside : InRange (PrivateSource.hints h.source.fifo.1) := decoded ▸ range
  let ts := h.source.realize ok inside (.empty SP1Field)
  obtain ⟨ids,checks,funds⟩ := h.source.realize_checked ok inside (.empty SP1Field)
  change ts.Installed _ at ids
  change ts.Checked at checks
  change h.source.Funds ts at funds
  rw [decoded] at ids
  let select (r : Part) := r.choose ts.nodes ts.words (w.tableAt 96) ram ts.suffixes (fun j => w.tableAt (.other j : Part).index)
  have replaces (r : Part) : (w.tableAt r.index).Replacement (select r) := by
    cases r with
    | node => exact replaceProvider (Providers.nodeProvider xs) (installed w).1 ids.1 checks.1 h.source.nodes prior.1 funds.1
    | word => exact replaceProvider (Providers.wordProvider xs) (installed w).2.1 ids.2.1 checks.2.1 h.source.words prior.2.1 funds.2.1
    | suffix => exact replaceProvider (Providers.suffixProvider xs) (installed w).2.2 ids.2.2 checks.2.2 h.source.suffixes prior.2.2 funds.2.2
    | ram => exact replacesRam
    | registers | other _ => exact Table.Replacement.keep _ (valid _ (List.getElem_mem _))
  let tables (i : Fin w.rows.tables.length) := select (part (i.cast (tableCount w)))
  have cert (i : Fin w.rows.tables.length) : w.rows.tables[i.val].Replacement (tables i) := by
    have cert := replaces (part (i.cast (tableCount w)))
    rw [index_part] at cert
    exact cert
  let rows := w.rows.refillTables tables cert
  have raw : rows.tables.map Table.table = h.arrays ts (h.registerRows c) ram := by
    rw [show rows.tables.map Table.table = _ from w.rows.refillTables_arrays tables cert]
    apply List.ext_getElem
    · simp only [HintOpening.arrays,List.length_ofFn,tableCount w]
    · intro i hi _
      simp only [List.length_ofFn] at hi
      let j := Fin.cast (tableCount w) (⟨i,hi⟩ : Fin w.rows.tables.length)
      change (List.ofFn fun m => (tables m).table)[i] = (h.arrays ts (h.registerRows c) ram)[i]
      simp only [HintOpening.arrays,List.getElem_ofFn,tables]
      change (select (part j)).table = (part j).choose _ _ _ _ _ _
      cases part j with
      | registers => exact (opened.registerRows_table n b k).symm
      | ram | node | word | suffix | other _ => simp [select,Part.choose,h,OpenedWitness.toHintOpening,collect,w]
  have build := (WitnessGeneration.assembleCells?_eq_some_iff (assembly ctx) ctx.header (h.arrays ts (h.registerRows c) ram) rows).mpr
    ⟨(w.rows.refillTables_header tables cert).trans header,raw⟩
  have suffix : h.suffix c = w.hints := by rw [HintOpening.suffix,decoded,List.drop_left]
  have accepted : (Providers.bootCircuit (hintCapacity n b k) c.publicInputs.hints).Spec h.source :=
    (Providers.bootCircuit_spec _ _).mpr ⟨ok, List.prefix_iff_exists_eq_append.mpr ⟨w.hints,decoded⟩,inside⟩
  change h.check c = true
  simp only [HintOpening.check,dite_eq_left accepted,decodedRam,Option.any_some,HintOpening.checkRestored,HintOpening.checkRestoredOn,HintOpening.checkRestoredWith,HintOpening.restoredRows?,Bool.and_eq_true]
  refine ⟨minimal,?_⟩
  rw [suffix]
  change (WitnessGeneration.assembleCells? (assembly ctx) ctx.header (h.arrays ts (h.registerRows c) ram)).any _ = true
  rw [build]
  apply (checkRows_iff c w.hints w.target rows).mpr
  refine ⟨w.events,?_⟩
  simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq,ProvableType.toElements_inj_iff]
  refine ⟨⟨observed,(w.rows.refillTables_header tables cert).trans header⟩,
    (checkExecution_iff ctx rows w.events).mpr ⟨(w.rows.refillTables_heights tables cert) ▸ heights,
      w.rows.refillTables_constraints tables cert (lookupFree ctx),?_,path⟩⟩
  exact fun ch member key => (w.rows.refillTables_balance tables cert ch key).trans (balanced ch member key)

/-- Compile a bounded physical boot opening for the supplied private suffix. -/
@[expose] def compileHintOpening? (c : BootClaim) (n b k : Nat) (hs : List Bytes) : Option (HintOpening n b k) :=
  match compileOpened? c hs with
  | none => none
  | some w => if w.native.hasHintCapacity n b k then some (w.toHintOpening n b k) else none

/-- Every successfully compiled opening passes the complete release check. -/
theorem compileHintOpening?_checked {c : BootClaim} {n b k : Nat} {hs : List Bytes} {h : HintOpening n b k}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileHintOpening? c n b k hs = some h) :
    h.check c = true := by
  unfold compileHintOpening? at built
  split at built
  next => contradiction
  next w made =>
    split at built
    next fits =>
      cases Option.some.inj built
      obtain ⟨room,space⟩ := w.native.hasHintCapacity_iff.mp fits
      obtain ⟨minimal,checked⟩ := compileOpened?_accepted made
      exact w.toHintOpening_checked minimal checked room space (w.native.hintSource_capacity checked preset).1
    next => contradiction

/-- At the public release budgets the raw format represents the exact boot language. -/
theorem language_iff_hintOpening (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ h : HintOpening c.limits.liveHints c.limits.liveHintBytes
      (2 ^ Nat.clog 2 ((c.limits.boundaryBytes - 125) / 8)), h.check c = true := by
  constructor
  · rintro ⟨hs,run⟩
    obtain ⟨w,made⟩ := Option.isSome_iff_exists.mp ((compileOpened?_isSome_iff c preset hs).mpr run)
    obtain ⟨minimal,ok⟩ := compileOpened?_accepted made
    obtain ⟨range,space⟩ := w.native.hintSource_capacity ok preset
    obtain ⟨x,got⟩ := Option.isSome_iff_exists.mp space
    obtain ⟨room,height,_⟩ := (w.native.hintSource?_eq_some_iff x).mp got
    exact ⟨_,w.toHintOpening_checked minimal ok room height range⟩
  · rintro ⟨h,ok⟩
    exact ⟨h.suffix c,h.sound c ok⟩

end SP1Clean.Export.BootExecution
