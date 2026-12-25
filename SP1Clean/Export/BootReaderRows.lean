module

public import SP1Clean.Export.BootSnapshotRelease
public import ToClean.Air.TableSlots

/-! # Local arithmetic of the outgoing register and RAM readers

Both readers use the private target in witness generation and membership channels.
Their local equations and physical widths depend only on the public circuit. The
same two bounded blocks therefore verify the actual native rows for every endpoint.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootReaderRows
open Circuit Air.Flat Semantics FormalModel Machine BootExecution Soundness
private abbrev reader (t : MemorySnapshot) (ram : Bool) : Component SP1Field := TraceGen.MixedTargetMemory.checkComponent t ram

private theorem lookup_eq (s t : ByteMemory) (a : Var Word SP1Field) (n lim : Nat) (name : String) :
    ((InitialMemoryLookup.main s lim a (tableName := name)).operations n).constraints =
      ((InitialMemoryLookup.main t lim a (tableName := name)).operations n).constraints := by
  simp only [InitialMemoryLookup.main, circuit_norm]

private theorem word_eq (s t : ByteMemory) (x : Var Word SP1Field) (n : Nat) (name : String) :
    ((InitialMemoryRead.main s x name).operations n).constraints =
      ((InitialMemoryRead.main t x name).operations n).constraints := by
  simp only [InitialMemoryRead.main, circuit_norm, GeneralFormalCircuit.toSubcircuit_constraints,
    InitialMemoryLookup.circuitNamed, lookup_eq s t]

private theorem reg_eq (s t : MemorySnapshot) (x : Var FinalRegisterCheck.RowInput SP1Field) (n : Nat) :
    (((FinalRegisterCheck.circuit s).main x).operations n).constraints =
      (((FinalRegisterCheck.circuit t).main x).operations n).constraints := by
  change ((Guarded.main (FinalRegisterCheck.activeCircuit s) (FinalRegisterCheck.guardSupported s) x).operations n).constraints =
    ((Guarded.main (FinalRegisterCheck.activeCircuit t) (FinalRegisterCheck.guardSupported t) x).operations n).constraints
  rw [Guarded.main_constraints, Guarded.main_constraints]
  congr 2
  change ((FinalRegisterCheck.main s x.1).operations n).constraints =
    ((FinalRegisterCheck.main t x.1).operations n).constraints
  simp only [FinalRegisterCheck.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_constraints,
    FinalRegisterValue.circuit,FinalRegisterValue.main]

private theorem ram_eq (s t : MemorySnapshot) (x : Var FinalRamCheck.RowInput SP1Field) (n : Nat) :
    (((FinalRamCheck.circuit s).main x).operations n).constraints =
      (((FinalRamCheck.circuit t).main x).operations n).constraints := by
  change ((Guarded.main (FinalRamCheck.activeCircuit s) (FinalRamCheck.guardSupported s) x).operations n).constraints =
    ((Guarded.main (FinalRamCheck.activeCircuit t) (FinalRamCheck.guardSupported t) x).operations n).constraints
  rw [Guarded.main_constraints, Guarded.main_constraints]
  congr 2
  change ((FinalRamCheck.main s x.1).operations n).constraints =
    ((FinalRamCheck.main t x.1).operations n).constraints
  simp only [FinalRamCheck.main,FinalRamValue.circuit,FinalRamValue.main,InitialMemoryRead.circuitNamed,
    circuit_norm,GeneralFormalCircuit.toSubcircuit_constraints,word_eq s.memory t.memory]

private theorem reg_len (s : MemorySnapshot) (x : Var FinalRegisterCheck.RowInput SP1Field) :
    (FinalRegisterCheck.circuit s).localLength x = 0 := by rfl

private theorem ram_len (s : MemorySnapshot) (x : Var FinalRamCheck.RowInput SP1Field) :
    (FinalRamCheck.circuit s).localLength x = 740 := by rfl

private theorem reader_width (s t : MemorySnapshot) (ram : Bool) :
    (reader s ram).width = (reader t ram).width := by
  cases ram
  · change (FinalRegisterCheck.circuit s).size = (FinalRegisterCheck.circuit t).size
    simp only [GeneralFormalCircuit.size_eq, reg_len]
  · change (FinalRamCheck.circuit s).size = (FinalRamCheck.circuit t).size
    simp only [GeneralFormalCircuit.size_eq, ram_len]

private theorem reader_equations (s t : MemorySnapshot) (ram : Bool) :
    (reader s ram).operations.constraints = (reader t ram).operations.constraints := by
  refine (reader s ram).constraints_eq.trans (Eq.trans ?_ (reader t ram).constraints_eq.symm)
  cases ram
  · exact reg_eq s t (varFromOffset FinalRegisterCheck.RowInput 0) (size FinalRegisterCheck.RowInput)
  · exact ram_eq s t (varFromOffset FinalRamCheck.RowInput 0) (size FinalRamCheck.RowInput)

private theorem reader_free (s : MemorySnapshot) (ram : Bool) : (reader s ram).operations.lookups = [] := by
  apply FinalMemoryChecks.checkTables_lookupFree s
  cases ram <;> exact List.getElem_mem _

/-- The register reader has only its typed input columns. -/
abbrev registerWidth := size FinalRegisterCheck.RowInput

/-- The RAM reader has 740 lookup and arithmetic witness columns after its typed input. -/
abbrev ramWidth := size FinalRamCheck.RowInput + 740

/-- The original physical rows and occupancy masks at the verifier's two public capacities. -/
abbrev Input (registers rows : Nat) :=
  ProvablePair (TableSlots.Input registerWidth registers) (TableSlots.Input ramWidth rows)

/-- Check every occupied register and RAM row, including all native padding. -/
def circuit (ref : MemorySnapshot) (registers rows : Nat) : FormalAssertion SP1Field (Input registers rows) :=
  ((TableSlots.block registerWidth registers (reader ref false).operations.constraints).contramap
    (J := Input registers rows) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).conjunction
    ((TableSlots.block ramWidth rows (reader ref true).operations.constraints).contramap
      Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm]))

/-- The two masked blocks need no assumptions about their submitted rows. -/
theorem assumptions (ref : MemorySnapshot) (registers rows : Nat) (x : Input registers rows SP1Field) :
    (circuit ref registers rows).Assumptions x := ⟨trivial, trivial⟩

/-- Place raw rows in the verifier layout using the public component at each position. -/
@[expose] def pack (registers rows : Nat) (rs ms : List (Array SP1Field)) : Input registers rows SP1Field :=
  (TableSlots.packCells registerWidth registers rs, TableSlots.packCells ramWidth rows ms)

private theorem table_iff {target : MemorySnapshot} (ref : MemorySnapshot) (ram : Bool) (capacity : Nat)
    (t : Table SP1Field) (installed : t.component = reader target ram) (room : t.length ≤ capacity) :
    (TableSlots.block (reader ref ram).width capacity (reader ref ram).operations.constraints).Spec
      (TableSlots.packCells (reader ref ram).width capacity t.table) ↔ t.Constraints := by
  apply TableSlots.packCells_iff t _ _ _ _ room
  · exact (congrArg (fun c : Component SP1Field => c.operations.constraints) installed).trans (reader_equations target ref ram)
  · exact (congrArg (fun c : Component SP1Field => c.operations.lookups) installed).trans (reader_free target ram)
  · exact (congrArg Component.width installed).trans (reader_width target ref ram)

/-- At the two registered positions, the arithmetic assertion agrees with both original
native table predicates for any witness whose two heights fit. -/
theorem witness_iff (ref : MemorySnapshot) (ctx : InstalledAssembly.Context)
    (w : EnsembleWitness (NativeShard.SpatialReads.Payload.assembly ctx)) (registers rows : Nat)
    (regRoom : ((targetCheckSlot ctx false).table w).length ≤ registers)
    (ramRoom : ((targetCheckSlot ctx true).table w).length ≤ rows) :
    (circuit ref registers rows).Spec (pack registers rows
      ((targetCheckSlot ctx false).table w).table ((targetCheckSlot ctx true).table w).table) ↔
      ((targetCheckSlot ctx false).table w).Constraints ∧ ((targetCheckSlot ctx true).table w).Constraints :=
  and_congr (table_iff ref false _ _ ((targetCheckSlot ctx false).table_component w) regRoom)
    (table_iff ref true _ _ ((targetCheckSlot ctx true).table_component w) ramRoom)

private def readerName (ram : Bool) : String :=
  if ram then "sp1.native.memory.check.ram.changes" else "sp1.native.memory.check.registers.changes"

private theorem reader_name (ctx : InstalledAssembly.Context)
    (w : EnsembleWitness (NativeShard.SpatialReads.Payload.assembly ctx)) (ram : Bool) :
    ((targetCheckSlot ctx ram).table w).component.circuit.name = readerName ram := by
  rw [(targetCheckSlot ctx ram).table_component w]
  cases ram <;> rfl

/-- All physical tables other than the two outgoing readers. Their messages remain in every ledger. -/
def remaining (name : String) : Bool := name != readerName false && name != readerName true

attribute [local irreducible] NativeShard.SpatialReads.Payload.assembly

/-- The reader filter excludes exactly the names at the two installed target checks. -/
theorem remaining_iff (ctx : InstalledAssembly.Context)
    (w : EnsembleWitness (NativeShard.SpatialReads.Payload.assembly ctx)) (name : String) :
    remaining name = true ↔ ∀ ram, name ≠ ((targetCheckSlot ctx ram).table w).component.circuit.name := by
  simp only [remaining, Bool.and_eq_true, bne_iff_ne, Bool.forall_bool, reader_name]

/-- Delegate the two local table checks while preserving the public boot header, occurrence
bounds and the chosen channel balances on the complete physical witness. -/
theorem checkRows_iff (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (NativeShard.SpatialReads.Payload.assembly (context c hs target)))
    (channels : String → Bool) :
    let ctx := context c hs target
    checkRowsOn c hs target w channels = true ↔
      checkRowsSelected c hs target w remaining channels = true ∧
        ((targetCheckSlot ctx false).table w).Constraints ∧ ((targetCheckSlot ctx true).table w).Constraints := by
  intro ctx
  let reg := (targetCheckSlot ctx false).table w
  let ram := (targetCheckSlot ctx true).table w
  let d := NativeShard.SpatialReads.Payload.description ctx
  have names := reader_name ctx w
  have first := d.checkSelected_split_table w (fun _ => true) channels reg ((targetCheckSlot ctx false).table_mem w) rfl
  have second := d.checkSelected_split_table w (fun name => true && name != reg.component.circuit.name) channels
    ram ((targetCheckSlot ctx true).table_mem w) (by
      change (true && ((targetCheckSlot ctx true).table w).component.circuit.name != ((targetCheckSlot ctx false).table w).component.circuit.name) = true
      rw [names true,names false]
      rfl)
  change (_ && d.checkSelected w (fun _ => true) channels) = true ↔
    (_ && d.checkSelected w remaining channels) = true ∧ reg.Constraints ∧ ram.Constraints
  simp only [Bool.and_eq_true,first,second]
  dsimp only [reg,ram]
  simp only [names,Bool.true_and]
  tauto

end SP1Clean.Export.BootReaderRows
