module

public import SP1CleanTest.Alignment.Audit.OneAddNativePremises
public import SP1Clean.Soundness.ProtectedLocalCore
import SP1Clean.Semantics.ISA.SyscallEncoding
public import ToClean.Air.FiniteLookup
public import SP1CleanTest.Core.StaticMembership

/-! # Shared ADD fixture and actual AIR evaluator

Test support for local-core regressions, host extensions, and the talk runner. All assertions,
fixed lookups, and interaction messages come from the actual component programs.
-/

public section

open Clean

namespace SP1CleanTest.Core.LocalCore.Fixture

open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.Soundness

abbrev Row := ℕ × List SP1Field
abbrev Ledger := List (String × List SP1Field × SP1Field)

@[expose] def image : ProgramImage := ⟨[(65536, 0x003100b3)], 65536, []⟩

@[expose] def source : ExecutionSnapshot where
  sail := { registers := ((configuredState 65536).regs.insert .x2 100).insert .x3 23
            memory := image.initialMemory }
  host := {}
  clock := 9

@[expose] def snapshot : MemorySnapshot := source.sail.memorySnapshot

@[expose] def publicInput : SP1PublicIO SP1Field where
  init_clk_0_16 := 9
  init_clk_16_24 := 0
  init_clk_24_32 := 0
  init_clk_32_48 := 0
  init_pc0 := 0
  init_pc1 := 1
  init_pc2 := 0
  final_clk_0_16 := 17
  final_clk_16_24 := 0
  final_clk_24_32 := 0
  final_clk_32_48 := 0
  final_pc0 := 4
  final_pc1 := 1
  final_pc2 := 0
  exit_code := 0
  is_execution_shard := 1
  committed_value_digest := Vector.replicate 32 0
  deferredProofsDigest := Vector.replicate 8 0
  commitSyscall := 0
  commitDeferredSyscall := 0

@[expose] def word (value : ℕ) : Word SP1Field := Word.ofBitVec64 (BitVec.ofNat 64 value)

@[expose] def sourceRegister (previous index : ℕ) : Row :=
  (0, (toElements (OrderedSnapshotProvider.populate
    (SnapshotRegisterProvider.populate snapshot (BitVec.ofNat 5 index)) previous index)).toList)

@[expose] def sourceRam : Row :=
  (1, (toElements (OrderedSnapshotProvider.populate
    (word 65536) 4 65536)).toList)

@[expose] def terminal (table previous : ℕ) : Row :=
  (table, (toElements (OrderedBoundaryEnd.populate (word previous)
    (OrderedMemoryEnsemble.endKey (p := SP1Prime)))).toList)

@[expose] def finalRecord (previous address clock value : ℕ) (epoch : ℕ := 0) : List SP1Field :=
  (toElements (OrderedMemoryProvider.populate
    (⟨epoch, clock, (word address)[0], (word address)[1], (word address)[2], word value⟩ : Channels.MemoryMsg SP1Field)
    previous address)).toList

@[expose] def baseRows : List Row :=
  [sourceRegister 0 1, sourceRegister 2 2, sourceRegister 3 3, sourceRam, terminal 2 65537,
    (3, finalRecord 0 1 13 123), (3, finalRecord 2 2 12 100), (3, finalRecord 3 3 11 23),
    (4, finalRecord 4 65536 0 (snapshot.memory.readWord 65536).toNat), terminal 5 65537,
    (7, Audit.OneAddNativePremises.inputs),
    (57, List.replicate (size HaltChip.Inputs) 0)]

@[expose] def withoutRam : List Row :=
  baseRows.filter (fun row => !([1, 2, 4, 5].contains row.1)) ++ [terminal 2 4, terminal 5 4]

@[expose] def evaluate (_image : ProgramImage) (_source : ExecutionSnapshot) (component : Component SP1Field) (inputs : List SP1Field)
    (extraLookups : List (FiniteLookup SP1Field) := []) : Bool × Ledger :=
  let program := component.circuit.main component.rowInputVar
  let env := (program.proverEnvironment (.empty _) (ProverHint.empty SP1Field) inputs).toEnvironment
  let operations := (program.operations component.rowOffset).toFlat
  let valid := inputs.length == component.rowOffset && operations.all fun operation =>
    match operation with
    | .assert expression => env expression == 0
    | .lookup lookup => extraLookups.any fun table => lookup.table.name == table.table.name &&
        table.rows.any (fun row => row.toArray == (lookup.entry.map env).toArray)
    | .witness .. | .interact .. => true
  (valid, (FlatOperation.interactions operations).map fun interaction =>
    (interaction.channel.name, (interaction.msg.map env).toList, (interaction.eval env).signedMult))

/-- Evaluate the whole verifier-fixed Program inventory, retaining unused and padding rows.
Counts come from actual consumer messages; empty-ROM count assertions are checked as well. -/
@[expose] def programEvaluation (image : ProgramImage) (ledger : Ledger) : Bool × Ledger :=
  let component := FixedProgramProvider.Preprocessed.component (p := SP1Prime) image
  let table := SP1CleanTest.StaticMembership.buildTable component [] ledger
    (.empty SP1Field) (ProverHint.empty SP1Field) (by simp)
  let valid := table.table.all fun row => component.operations.constraints.all fun expression =>
    expression.eval (table.environment row) == 0
  (valid, table.interactions.map fun interaction =>
    (interaction.channel.name, interaction.msg.toList, interaction.signedMult))

/-- One real provider row for each Byte demand. Provider input shapes are checked at their actual
table indices; unused families are empty. The fixture needs U8Range, LTU, MSB, and fixed Range. -/
@[expose] def byteProvider (entry : String × List SP1Field × SP1Field) : Option Row :=
  if entry.1 != "SP1Byte" || entry.2.2 == 0 then none else
  match entry.2.1 with
  | [opcode, a, b, c] =>
    if opcode == 3 then some (32, [b, c, -entry.2.2])
    else if opcode == 4 then some (37, [b, c, -entry.2.2])
    else if opcode == 5 then some (33, [b, -entry.2.2])
    else if opcode == 6 && b.val < 17 then some (38 + b.val, [a, -entry.2.2])
    else some (60, [])
  | _ => some (60, [])

end SP1CleanTest.Core.LocalCore.Fixture
