module

meta import Clean.Circuit.WitnessExport
meta import SP1Clean.Native.Operations.CommitmentStatement
meta import SP1Clean.Proofs.Chips.HostCommitChip.Populate
meta import SP1Clean.Soundness.HostHintQueueBoundary
meta import SP1Clean.Soundness.LocalCoreTransport
meta import SP1Clean.Soundness.ProtectedOrdinaryReceipt
meta import SP1CleanTest.Alignment.Support.LocalCoreFixture
import SP1Clean.Soundness.LocalCoreTransport
import SP1Clean.Soundness.WalkTimeline
import SP1Clean.Soundness.ProtectedLocalCore
import SP1Clean.Soundness.ProtectedOrdinaryReceipt
import SP1Clean.Soundness.HostHintQueueBoundary
public import SP1Clean.Native.Operations.CommitmentStatement
import SP1Clean.Proofs.Chips.HostCommitChip.Populate
public import SP1Clean.Semantics.Host.HostSnapshot
public import SP1Clean.Semantics.Memory.InstructionWrite
public import SP1CleanTest.Alignment.Support.LocalCoreFixture
public import ToClean.Air.FiniteLookup
public import Clean.Circuit.WitnessExport

/-! # Complete local-assembly constraint and ledger regression

The fixture starts at clock 9 with nonzero source registers and executes ADD. Rows are interpreted
at their actual indices in the 61-table local assembly. All assertions, fixed lookups, public
verifier interactions, channel membership, count bounds, and full-message balances are checked.
Byte/Range demands are closed by executing the actual provider circuits. An active HINT_LEN fixture
checks the wide syscall edge and all three Memory pairs, and records the unclosed host-result
binding with a concrete forged-return example. Same-register accesses and a real State clock carry
exercise the grounding interfaces; stopped-source rows are rejected while identities remain valid.
This is AIR conformance, not an execution theorem. The whole-assembly checks are listed in `checks`
and run compiled by `lake exe sp1Checks`.
-/

public section

open Clean

-- Local bank and memory preservation checks; complete public-statement binding is
-- tested by the installed commitment export fixtures.

namespace SP1CleanTest.Core.LocalCore

open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.Soundness

private abbrev Row := ℕ × List SP1Field
private abbrev Ledger := List (String × List SP1Field × SP1Field)

open Fixture

private def evaluateRow (image : ProgramImage) (source : ExecutionSnapshot) (row : Row)
    (guarded : Bool := false) : Bool × Ledger :=
  let tables := if guarded then Soundness.ProtectedLocalCore.tables image source
    else Soundness.LocalCore.tables image source
  match tables[row.1]? with
  | none => (false, [])
  | some component =>
    let result := evaluate image source component row.2
    (StaticMembership.acceptsSeed component && result.1, result.2)

private def check (image : ProgramImage) (source : ExecutionSnapshot) (pi : SP1PublicIO SP1Field) (rows : List Row)
    (guarded : Bool := false) : Bool :=
  let assembly := if guarded then Soundness.ProtectedLocalCore.ensemble (p := SP1Prime) image source
    else Soundness.LocalCore.ensemble image source
  let head := (true, assembly.verifierOperations.interactionValues
    (Environment.fromInput pi (ProverData.empty SP1Field)) |>.map fun interaction =>
      (interaction.channel.name, interaction.msg.toList, interaction.signedMult))
  let initial := head :: rows.map (fun row => evaluateRow image source row guarded)
  let demands := (initial.flatMap Prod.snd).filterMap byteProvider
  let evaluated := initial ++ demands.map (fun row => evaluateRow image source row guarded)
  let consumers := evaluated.flatMap Prod.snd
  let program := programEvaluation image consumers
  let ledger := consumers ++ program.2 ++ StaticMembership.providerLedger source.sail.memorySnapshot.registerTable consumers
    (SnapshotRegisterProvider.membership_height_lt_uint64 source.sail.memorySnapshot) ++
    StaticMembership.providerLedger
      (InitialMemoryLookup.membership source.sail.memory (2 ^ 48) "sp1.native.initial_memory") consumers
        (InitialMemoryLookup.membership_height_lt_uint64 source.sail.memory "sp1.native.initial_memory") ++
    (if guarded then StaticMembership.providerLedger image.writePermissionTable consumers
      (WritePermissionProvider.membership_height_lt_uint64 image) else [])
  evaluated.all Prod.fst && program.1 && decide (ledger.length < SP1Prime) &&
    ledger.all fun (name, message, _) =>
      (assembly.channels.map RawChannel.name).contains name &&
        ((ledger.filter (fun entry => entry.1 == name && entry.2.1 == message)).map
          (fun entry => entry.2.2)).sum == 0

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable (Soundness.LocalCore.verifier (p := SP1Prime) image source)

private def twoImage : ProgramImage := ⟨[(65536, 0x003100b3), (65540, 0x003100b3)], 65536, []⟩

private def twoSource : ExecutionSnapshot := { source with sail.memory := twoImage.initialMemory }

private def secondAdd : Row := (7, TraceGenTests.rTypeEventInputs
  { Audit.OneAddNativePremises.event with
    clk := 17, pc := 65540, tsA := 21, prevTsA := 13, prevA := 123,
    tsB := 20, prevTsB := 12, tsC := 19, prevTsC := 11 })

private def paddingAdd : Row := (7, List.replicate (size AddChip.Inputs) 0)

private def twoPublic : SP1PublicIO SP1Field :=
  { publicInput with final_clk_0_16 := 25, final_pc0 := 8 }

private def twoRows : List Row :=
  [sourceRegister 0 1, sourceRegister 2 2, sourceRegister 3 3, terminal 2 4,
    (3, finalRecord 0 1 21 123), (3, finalRecord 2 2 20 100), (3, finalRecord 3 3 19 23), terminal 5 4,
    secondAdd, paddingAdd, (7, Audit.OneAddNativePremises.inputs),
    (57, List.replicate (size HaltChip.Inputs) 0)]

private def identityPublic : SP1PublicIO SP1Field :=
  { publicInput with final_clk_0_16 := 9, final_pc0 := 0, is_execution_shard := 0 }

private def identityRows : List Row :=
  [terminal 2 0, terminal 5 0, paddingAdd, (57, List.replicate (size HaltChip.Inputs) 0)]

private def aliasImage : ProgramImage := ⟨[(65536, 0x001080b3)], 65536, []⟩

private def aliasSource : ExecutionSnapshot :=
  { source with
    sail.registers := source.sail.registers.insert .x1 100
    sail.memory := aliasImage.initialMemory }

private def aliasEvent : TraceGenTests.AluEventRec :=
  { Audit.OneAddNativePremises.event with
    a := 200, c := 100, opB := 1, opC := 1, prevA := 100, prevTsA := 12, prevTsB := 11 }

private def aliasRows : List Row :=
  [(0, (toElements (OrderedSnapshotProvider.populate
    (SnapshotRegisterProvider.populate aliasSource.sail.memorySnapshot 1#5) 0 1)).toList), terminal 2 2,
    (3, finalRecord 0 1 13 200), terminal 5 2,
    (7, TraceGenTests.rTypeEventInputs aliasEvent), (57, List.replicate (size HaltChip.Inputs) 0)]

private def clockEvent (clock : ℕ) : TraceGenTests.AluEventRec :=
  { Audit.OneAddNativePremises.event with clk := clock, tsA := clock + 4, tsB := clock + 3, tsC := clock + 2 }

private def clockPublic (clock : ℕ) : SP1PublicIO SP1Field :=
  { publicInput with
    init_clk_0_16 := (clock % 65536 : ℕ)
    init_clk_16_24 := (clock / 65536 % 256 : ℕ)
    final_clk_0_16 := ((clock + 8) % 65536 : ℕ)
    final_clk_16_24 := ((clock + 8) / 65536 % 256 : ℕ)
    final_clk_24_32 := ((clock + 8) / 2 ^ 24 : ℕ) }

private def clockRows (clock : ℕ) : List Row :=
  [sourceRegister 0 1, sourceRegister 2 2, sourceRegister 3 3, terminal 2 4,
    (3, finalRecord 0 1 (clock + 4) 123), (3, finalRecord 2 2 (clock + 3) 100),
    (3, finalRecord 3 3 (clock + 2) 23), terminal 5 4,
    (7, TraceGenTests.rTypeEventInputs (clockEvent clock)), (57, List.replicate (size HaltChip.Inputs) 0)]

private def clockCarry : Row := (56, (toElements ({
    next_clk_32_48 := 0, next_clk_24_32 := 1, next_clk_16_24 := 0, next_clk_0_16 := 1,
    clk_high := 0, clk_low := 2 ^ 24 + 1, next_pc0 := 4, next_pc1 := 1, next_pc2 := 0,
    pc0 := 4, pc1 := 1, pc2 := 0, is_clk := 1, is_real := 1 } : StateBumpChip.Inputs SP1Field)).toList)

private def syscallImage : ProgramImage := ⟨[(65536, 0x00000073)], 65536, []⟩

private def syscallProgram : GuestProgram := syscallImage.toGuestProgram (by decide)

private def syscallPolicy : HostPolicy :=
  ⟨⟨fun address => decide (65536 ≤ address ∧ address < 65540), 65536, 2 ^ 48⟩, SP1Prime⟩

private def syscallSource : ExecutionSnapshot where
  sail := { registers := (((configuredState 65536).regs.insert .x5 240).insert .x10 7).insert .x11 9
            memory := syscallImage.initialMemory }
  host := { io := ⟨[[1, 2, 3]], []⟩ }
  clock := 9

private def syscallInput (result : ℕ) : SyscallInstrsChip.Inputs SP1Field :=
  { state := ⟨0, 0, 9, #v[0, 1, 0]⟩
    op_a := 5, op_a_memory := ⟨word 240, ⟨0, 12⟩⟩, op_a_0 := 0
    op_b := 10, op_b_memory := ⟨word 7, ⟨0, 11⟩⟩
    op_c := 11, op_c_memory := ⟨word 9, ⟨0, 10⟩⟩
    next_pc := #v[4, 1, 0], is_halt := 0
    op_a_value := word result, syscall_id_bytes := U16toU8OperationSafe.populate (word 240)
    is_enter_unconstrained := IsZeroOperation.populate (237 : SP1Field)
    is_hint_len := IsZeroOperation.populate (0 : SP1Field)
    is_halt_zero := IsZeroOperation.populate (240 : SP1Field)
    is_commit := IsZeroOperation.populate (224 : SP1Field)
    is_commit_deferred := IsZeroOperation.populate (214 : SP1Field)
    digest_index_bits := Vector.replicate 8 0, digest_word := 0
    op_b_cmp := ⟨1⟩, op_c_cmp := ⟨1⟩, is_real := 1 }

private def syscallRows (result : ℕ) : List Row :=
  let sourceRow (previous index : ℕ) : Row :=
    (0, (toElements (OrderedSnapshotProvider.populate
      (SnapshotRegisterProvider.populate syscallSource.sail.memorySnapshot (BitVec.ofNat 5 index))
      previous index)).toList)
  [sourceRow 0 5, sourceRow 6 10, sourceRow 11 11, terminal 2 12,
    (3, finalRecord 0 5 13 result), (3, finalRecord 6 10 12 7), (3, finalRecord 11 11 11 9), terminal 5 12,
    (57, List.replicate (size HaltChip.Inputs) 0), (58, (toElements (syscallInput result)).toList)]

private def syscallPublic : SP1PublicIO SP1Field := { publicInput with final_clk_0_16 := 273 }

private def commitSource : ExecutionSnapshot :=
  { syscallSource with
    sail.registers := (((syscallSource.sail.registers.insert .x5 16).insert .x10 0).insert .x11 65537).insert .x20 907
    sail.memory := ((syscallSource.sail.memory.write 8 19).write 80000 42).write (2 ^ 48 - 1) 55
    host := {
      committed := #v[11, 22, 33, 44, 55, 66, 77, 88],
      deferred := #v[101, 102, 103, 104, 105, 106, 107, 108],
      io.publicOutput := [41, 42], stdout := [11, 12], stderr := [13],
      requests := [⟨15, [7]⟩], replies := [⟨⟨16, [5]⟩, [[6]]⟩] } }

private def commitTarget : HostState :=
  { commitSource.host with committed := commitSource.host.committed.set 0 65537 }

private def commitInstruction : SyscallInstrsChip.Inputs SP1Field :=
  { syscallInput 16 with
      op_a_memory.prev_value := word 16, op_b_memory.prev_value := word 0,
      op_c_memory.prev_value := word 65537,
      syscall_id_bytes := U16toU8OperationSafe.populate (word 16),
      is_enter_unconstrained := IsZeroOperation.populate (13 : SP1Field),
      is_hint_len := IsZeroOperation.populate (-224 : SP1Field),
      is_halt_zero := IsZeroOperation.populate (16 : SP1Field),
      is_commit := IsZeroOperation.populate (0 : SP1Field),
      is_commit_deferred := IsZeroOperation.populate (-10 : SP1Field),
      digest_index_bits := #v[1, 0, 0, 0, 0, 0, 0, 0], digest_word := #v[1, 0, 1, 0] }

private def commitHandler : HostCommitChip.Inputs SP1Field :=
  HostCommitChip.populate false (HostCallChip.message commitInstruction)
    (HostCommitBoundary.start (HostCommitEnsemble.sourceValues false commitSource.host))

private def commitRows : List Row :=
  let sourceRow (previous index : ℕ) : Row :=
    (0, (toElements (OrderedSnapshotProvider.populate
      (SnapshotRegisterProvider.populate commitSource.sail.memorySnapshot (BitVec.ofNat 5 index))
      previous index)).toList)
  [sourceRow 0 5, sourceRow 6 10, sourceRow 11 11, terminal 2 12,
    (3, finalRecord 0 5 13 16), (3, finalRecord 6 10 12 0),
    (3, finalRecord 11 11 11 65537), terminal 5 12,
    (57, List.replicate (size HaltChip.Inputs) 0),
    (58, (toElements commitInstruction).toList), (66, (toElements (M := HostCommitChip.RowInput) (commitHandler, 1)).toList),
    (88, (toElements (commitHandler.next 0)).toList),
    (89, (toElements (HostCommitBoundary.start
      (HostCommitEnsemble.sourceValues true commitSource.host))).toList)]

/-- Explicit fixed declaration fixture; independent of the mutable target bank. -/
private def commitStatement : CommitmentStatement :=
  ⟨(Vector.replicate 8 0).set 0 65537, Vector.replicate 8 0, true, false⟩

/-- Separate Memory balance only to identify the cause of a negative fixture. Full acceptance
below requires both checks. The first still checks every constraint, lookup and other channel. -/
private def hostAssembly (source : ExecutionSnapshot) (target : HostState) : Ensemble SP1Field SP1PublicIO :=
  let registered := HostFinalMemory.source_registration (p := SP1Prime) syscallImage source source.sail.memorySnapshot
  HostHintQueueBoundary.ensemble syscallImage source
    (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints) target HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints) (HostFinalMemory.sourceChannels source.sail.memorySnapshot)
    (HostHintReadLocal.source_unique_names syscallImage source source.host.io.hints)
    registered.unique (fun component member => registered.tables component (by
      simpa only [List.append_assoc] using
        List.mem_append_left (FinalMemoryChecks.checkTables source.sail.memorySnapshot) member)) registered.boundary

private def installedChecks (source : ExecutionSnapshot) (input : SP1PublicIO SP1Field)
    (target : HostState) (rows : List Row) (statement : CommitmentStatement := default) : Bool × Bool :=
  let assembly := hostAssembly source target
  let evaluateAt (row : Row) := match assembly.tables[row.1]? with
    | none => (false, [])
    | some component =>
      let result := evaluate syscallImage source component row.2
      (StaticMembership.acceptsSeed component && result.1, result.2)
  let head := (true, assembly.verifierOperations.interactionValues
    (Environment.fromInput input (ProverData.empty SP1Field)) |>.map fun interaction =>
      (interaction.channel.name, interaction.msg.toList, interaction.signedMult))
  let initial := head :: rows.map evaluateAt
  let demands := (initial.flatMap Prod.snd).filterMap byteProvider
  let evaluated := initial ++ demands.map evaluateAt
  let consumers := evaluated.flatMap Prod.snd
  let program := programEvaluation syscallImage consumers
  let ledger := consumers ++ program.2 ++ StaticMembership.providerLedger source.sail.memorySnapshot.registerTable consumers
    (SnapshotRegisterProvider.membership_height_lt_uint64 source.sail.memorySnapshot) ++
    StaticMembership.providerLedger
      (InitialMemoryLookup.membership source.sail.memory (2 ^ 48) "sp1.native.initial_memory") consumers
        (InitialMemoryLookup.membership_height_lt_uint64 source.sail.memory "sp1.native.initial_memory") ++
    StaticMembership.providerLedger syscallImage.writePermissionTable consumers
      (WritePermissionProvider.membership_height_lt_uint64 syscallImage) ++
    StaticMembership.payloadLedger (CommitmentDeclaration.table statement)
      CommitmentDeclaration.channel (fun _ _ _ => trivial) consumers
      (CommitmentDeclaration.height_bounded statement)
  let balanced (entry : String × List SP1Field × SP1Field) :=
    ((ledger.filter (fun other => other.1 == entry.1 && other.2.1 == entry.2.1)).map
      (fun other => other.2.2)).sum == 0
  (evaluated.all Prod.fst && program.1 && decide (ledger.length < SP1Prime) &&
    ledger.all (fun entry => ((CommitmentDeclaration.channel (p := SP1Prime)).name ::
        assembly.channels.map RawChannel.name).contains entry.1 &&
      (entry.1 == "SP1Memory" || balanced entry)),
    ledger.all (fun entry => entry.1 != "SP1Memory" || balanced entry))

private def commitChecks (target : HostState) (rows : List Row) : Bool × Bool :=
  installedChecks commitSource syscallPublic target rows commitStatement

private def checkCommit (target : HostState) (rows : List Row) : Bool :=
  let checked := commitChecks target rows
  checked.1 && checked.2

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable (HaltPaddingChip.circuit (p := SP1Prime))

private def epochRows (epoch : ℕ) : List Row :=
  let refresh (index value : ℕ) : Row :=
    let input : MemoryBumpChip.Inputs SP1Field :=
      { access := ⟨word value, ⟨0, 0, 0, ((epoch - 1) % 65536 : ℕ), ((epoch - 1) / 65536 : ℕ)⟩⟩
        addr := index, clk_0_16 := 0, clk_16_24 := 0, clk_24_32 := (epoch % 256 : ℕ)
        clk_32_48 := (epoch / 256 : ℕ), is_real := 1 }
    (55, (toElements input).toList)
  let input := { syscallInput 3 with state.clk_high := (epoch : SP1Field) }
  ((((syscallRows 3).set 4 (3, finalRecord 0 5 13 3 epoch)).set 5 (3, finalRecord 6 10 12 7 epoch)).set
    6 (3, finalRecord 11 11 11 9 epoch)).set 9 (58, (toElements input).toList) ++
      [refresh 5 240, refresh 10 7, refresh 11 9]

private def haltSource (exit : ℕ) : ExecutionSnapshot :=
  { syscallSource with
    sail.registers := (syscallSource.sail.registers.insert .x5 0).insert .x10 (BitVec.ofNat 64 exit) }

private def haltInput (exit : ℕ) : HaltChip.Inputs SP1Field :=
  { state := ⟨0, 0, 9, #v[0, 1, 0]⟩
    x5_memory := ⟨word 0, ⟨0, 12⟩⟩
    x10_memory := ⟨word exit, ⟨0, 11⟩⟩
    x11_memory := ⟨word 9, ⟨0, 10⟩⟩
    is_real := 1 }

private def haltPublic (exit : ℕ) : SP1PublicIO SP1Field :=
  { syscallPublic with final_pc0 := 1, final_pc1 := 0, exit_code := exit }

private def haltRows (exit : ℕ) : List Row :=
  let sourceRow (previous index : ℕ) : Row :=
    (0, (toElements (OrderedSnapshotProvider.populate
      (SnapshotRegisterProvider.populate (haltSource exit).sail.memorySnapshot (BitVec.ofNat 5 index))
      previous index)).toList)
  [sourceRow 0 5, sourceRow 6 10, sourceRow 11 11, terminal 2 12,
    (3, finalRecord 0 5 13 0), (3, finalRecord 6 10 12 exit), (3, finalRecord 11 11 11 9), terminal 5 12,
    (57, (toElements (haltInput exit)).toList)]

private def unchangedBanks (host : HostState) : List Row :=
  [(88, (toElements (HostCommitBoundary.start (HostCommitEnsemble.sourceValues false host))).toList),
   (89, (toElements (HostCommitBoundary.start (HostCommitEnsemble.sourceValues true host))).toList)]

private def haltInstruction (exit : ℕ) : SyscallInstrsChip.Inputs SP1Field :=
  { syscallInput 0 with
      op_a_memory.prev_value := word 0, op_b_memory.prev_value := word exit,
      next_pc := #v[1, 0, 0], is_halt := 1,
      syscall_id_bytes := U16toU8OperationSafe.populate (word 0),
      is_enter_unconstrained := IsZeroOperation.populate (-3 : SP1Field),
      is_hint_len := IsZeroOperation.populate (-240 : SP1Field),
      is_halt_zero := IsZeroOperation.populate (0 : SP1Field),
      is_commit := IsZeroOperation.populate (-16 : SP1Field),
      is_commit_deferred := IsZeroOperation.populate (-26 : SP1Field) }

private def installedHaltRows (exit : ℕ) (legacy : Bool) : List Row :=
  (if legacy then haltRows exit else
    (haltRows exit).filter (fun row => row.1 != 57) ++
      [(58, (toElements (haltInstruction exit)).toList),
       (64, (toElements (HostHaltChip.populate (HostCallChip.message (haltInstruction exit)))).toList)]) ++
    unchangedBanks (haltSource exit).host

private def checkInstalledHalt (exit publicExit : ℕ) (rows : List Row) : Bool :=
  let checked := installedChecks (haltSource exit) (haltPublic publicExit)
    { (haltSource exit).host with exitCode := some (BitVec.ofNat 32 exit) } rows
  checked.1 && checked.2

private def checkTerminalIdentity (initial final : Option (BitVec 32)) : Bool × Bool :=
  let incoming := { haltSource 0 with host.exitCode := initial }
  installedChecks incoming identityPublic { incoming.host with exitCode := final }
    (identityRows ++ unchangedBanks incoming.host)

private def storeRomImage : ProgramImage := ⟨[(65536, 0x00110023)], 65536, []⟩

private def storeRomSource : ExecutionSnapshot :=
  { source with
    sail := { registers := ((configuredState 65536).regs.insert .x1 0).insert .x2 65536
              memory := storeRomImage.initialMemory } }

private def storeRomInput : StoreByteChip.Inputs SP1Field :=
  { is_real := 1, state := ⟨0, 0, 9, #v[0, 1, 0]⟩
    adapter :=
      { op_a := 1, op_a_memory := ⟨word 0, ⟨0, 12⟩⟩, op_a_0 := 0,
        op_b := 2, op_b_memory := ⟨word 65536, ⟨0, 11⟩⟩, op_c_imm := word 0 }
    memory_access :=
      { prev_value := word 0x00110023, access_timestamp := ⟨0, 0, 1, 9, 0⟩ }
    offset_bit := #v[0, 0, 0], mem_limb := 0x23, mem_limb_low_byte := 0x23
    register_low_byte := 0, increment := -(0x23 : SP1Field), store_value := word 0x00110000 }

private def storeRomRows : List Row :=
  let sourceRow (previous index : ℕ) : Row :=
    (0, (toElements (OrderedSnapshotProvider.populate
      (SnapshotRegisterProvider.populate storeRomSource.sail.memorySnapshot (BitVec.ofNat 5 index))
      previous index)).toList)
  [sourceRow 0 1, sourceRow 2 2,
    (1, (toElements (OrderedSnapshotProvider.populate
      (word 65536) 3 65536)).toList),
    terminal 2 65537,
    (3, finalRecord 0 1 13 0), (3, finalRecord 2 2 12 65536),
    (4, finalRecord 3 65536 10 0x00110000), terminal 5 65537,
    (25, (toElements storeRomInput).toList), (57, List.replicate (size HaltChip.Inputs) 0)]

private def permissionRow (address : ℕ) : Row :=
  (61, ((WritePermissionProvider.populate? (p := SP1Prime) storeRomImage address).map
    (fun input => (toElements input).toList)).getD [])

private def sameValueRomSource : ExecutionSnapshot :=
  { storeRomSource with sail.registers := storeRomSource.sail.registers.insert .x1 0x23 }

private def sameValueRomInput : StoreByteChip.Inputs SP1Field :=
  { storeRomInput with
    adapter.op_a_memory.prev_value := word 0x23,
    register_low_byte := 0x23, increment := 0, store_value := word 0x00110023 }

private def sameValueRomRows : List Row :=
  let sourceRow (previous index : ℕ) : Row :=
    (0, (toElements (OrderedSnapshotProvider.populate
      (SnapshotRegisterProvider.populate sameValueRomSource.sail.memorySnapshot (BitVec.ofNat 5 index))
      previous index)).toList)
  [sourceRow 0 1, sourceRow 2 2,
    (1, (toElements (OrderedSnapshotProvider.populate
      (word 65536) 3 65536)).toList),
    terminal 2 65537,
    (3, finalRecord 0 1 13 0x23), (3, finalRecord 2 2 12 65536),
    (4, finalRecord 3 65536 10 0x00110023), terminal 5 65537,
    (25, (toElements sameValueRomInput).toList), (57, List.replicate (size HaltChip.Inputs) 0)]

private def besideRomSource : ExecutionSnapshot :=
  { storeRomSource with
    sail.registers := (storeRomSource.sail.registers.insert .x1 127).insert .x2 65540 }

private def besideRomInput : StoreByteChip.Inputs SP1Field :=
  { storeRomInput with
    adapter.op_a_memory.prev_value := word 127
    adapter.op_b_memory.prev_value := word 65540
    offset_bit := #v[0, 0, 1], mem_limb := 0, mem_limb_low_byte := 0
    register_low_byte := 127, increment := 127, store_value := word 0x7f00110023 }

private def besideRomRows : List Row :=
  let sourceRow (previous index : ℕ) : Row :=
    (0, (toElements (OrderedSnapshotProvider.populate
      (SnapshotRegisterProvider.populate besideRomSource.sail.memorySnapshot (BitVec.ofNat 5 index))
      previous index)).toList)
  [sourceRow 0 1, sourceRow 2 2,
    (1, (toElements (OrderedSnapshotProvider.populate
      (word 65536) 3 65536)).toList),
    terminal 2 65537,
    (3, finalRecord 0 1 13 127), (3, finalRecord 2 2 12 65540),
    (4, finalRecord 3 65536 10 0x7f00110023), terminal 5 65537,
    (25, (toElements besideRomInput).toList), (57, List.replicate (size HaltChip.Inputs) 0)]

private def receiptStore (source : ExecutionSnapshot) (input : StoreByteChip.Inputs SP1Field) :=
  evaluate storeRomImage source (ProtectedOrdinaryReceipt.component .storeByte) (toElements input).toList

private def receiptPermission (source : ExecutionSnapshot) (input : StoreByteChip.Inputs SP1Field)
    (permissions : List (List SP1Field)) : Bool :=
  let produced := receiptStore source input
  let providers := permissions.map fun row =>
    evaluate storeRomImage source (WritePermissionProvider.component storeRomImage) row
  let complete := (produced :: providers).flatMap (·.2)
  let ledger := complete.filter
    (fun entry => entry.1 == (WritePermissionProvider.channel (p := SP1Prime)).name)
  produced.1 && providers.all (·.1) &&
    StaticMembership.check storeRomImage.writePermissionTable complete
      (WritePermissionProvider.membership_height_lt_uint64 storeRomImage) && ledger.all (fun key =>
    ((ledger.filter (fun item => item.2.1 == key.2.1)).map (·.2.2)).sum == 0)

/-- info: exportable ✓ (4 witness cells) -/
#guard_msgs in
#assert_exportable (ProtectedStore.byte (p := SP1Prime))

/-- info: exportable ✓ (4 witness cells) -/
#guard_msgs in
#assert_exportable (ProtectedStore.half (p := SP1Prime))

/-- info: exportable ✓ (4 witness cells) -/
#guard_msgs in
#assert_exportable (ProtectedStore.word (p := SP1Prime))

/-- info: exportable ✓ (4 witness cells) -/
#guard_msgs in
#assert_exportable (ProtectedStore.double (p := SP1Prime))

/-- info: exportable ✓ (94 witness cells) -/
#guard_msgs in
#assert_exportable (WritePermissionProvider.circuit (p := SP1Prime) storeRomImage)

set_option compiler.extract_closed false in
/-- Every whole-assembly regression above, as a named Boolean decision. These are the decisions
`native_decide` used to evaluate for the former theorems; Lean's interpreter spent 173 of this file's
180 s on them. The compiled `sp1Checks` driver (`scripts/sp1Checks.lean`) runs them instead. Closed-term
extraction is off so that each check runs (and is timed) when the driver calls it. -/
def checks : List (String × (Unit → Bool)) := [
  -- The full local fixture has an active instruction, nonzero incoming registers, and no boot clock.
  ("activeLocalShard", fun _ => decide (
      check image source publicInput baseRows = true)),
  -- State endpoints are bound to the physical instruction ledger, not chosen independently.
  ("rejectsWrongEndpoints", fun _ => decide (
      [check image source { publicInput with init_clk_0_16 := 1 } baseRows,
      check image source { publicInput with final_clk_0_16 := 18 } baseRows,
      check image source { publicInput with final_pc0 := 8 } baseRows] = [false, false, false])),
  -- Changing fixed incoming values or removing a register invalidates this physical witness.
  ("rejectsWrongSource", fun _ => decide (
      [check image { source with sail.registers := source.sail.registers.insert .x2 101 } publicInput baseRows,
      check image { source with sail.registers := source.sail.registers.erase .x2 } publicInput baseRows,
      check image { source with sail.memory := source.sail.memory.write 65536 0 } publicInput baseRows] =
      [false, false, false])),
  -- The source's actual PC and clock cannot differ from the public incoming token.
  ("rejectsUnboundSource", fun _ => decide (
      [check image { source with clock := 10 } publicInput baseRows,
      check image { source with sail.registers := source.sail.registers.insert .PC 65540 } publicInput baseRows,
      check image { source with clock := 2 ^ 48 + 9 } publicInput baseRows,
      check image { source with sail.registers := source.sail.registers.insert .PC (2 ^ 48 + 65536) }
      publicInput baseRows] = [false, false, false, false])),
  -- Platform configuration is checked even when the affected register is untouched by the row.
  ("rejectsInvalidPlatform", fun _ => decide (
      [check image { source with sail.registers := source.sail.registers.insert .misa 0 } publicInput baseRows,
      check image { source with sail.registers := source.sail.registers.insert .misa 4100 } publicInput baseRows,
      check image { source with sail.registers := source.sail.registers.insert .mstatus 8 } publicInput baseRows,
      check image { source with sail.registers := source.sail.registers.erase .pma_regions } publicInput baseRows] =
      [false, false, false, false])),
  -- ROM agreement is enforced even when no source/final RAM row reads the changed code byte.
  ("checksUntouchedRom", fun _ => decide (
      check image source publicInput withoutRam = true ∧
      check image { source with sail.memory := source.sail.memory.write 65536 0 } publicInput withoutRam = false)),
  -- Missing or duplicate source records fail the actual Memory/order balances.
  ("rejectsBrokenInventory", fun _ => decide (
      [check image source publicInput (baseRows.drop 1),
      check image source publicInput (sourceRegister 0 1 :: baseRows),
      check image source publicInput (baseRows.filter (fun row => row.1 != 2)),
      check image source publicInput (baseRows.filter (fun row => row.1 != 4))] =
      [false, false, false, false])),
  -- A forged final value cannot be hidden by keeping the same canonical address and clock.
  ("rejectsWrongFinalValue", fun _ => decide (
      check image source publicInput (baseRows.set 5 (3, finalRecord 0 1 13 124)) = false)),
  -- Fetch authentication rejects an unavailable ROM and prover-supplied fixed-column rows.
  ("rejectsUnauthenticatedFetch", fun _ => decide (
      [check { image with rom := [] } source publicInput baseRows,
      check image source publicInput (baseRows ++ [(6, List.replicate 17 0)])] =
      [false, false])),
  -- The physical ADD rows are reversed, with padding between them; the ledger still closes
  -- for the two-step local segment. Duplicating an active occurrence invalidates it.
  ("acceptsReorderedPaddedSegment", fun _ => decide (
      check twoImage twoSource twoPublic twoRows = true ∧
      check twoImage twoSource twoPublic (secondAdd :: twoRows) = false)),
  -- A zero-step segment has equal State endpoints and empty touched inventories. The same
  -- identity is accepted for a stopped host; this does not permit a semantic step after HALT.
  ("acceptsEmptySegments", fun _ => decide (
      check image source identityPublic identityRows = true ∧
      check image { source with host.exitCode := some 0 } identityPublic identityRows = true)),
  -- ADD x1,x1,x1 uses one source/final location and three consecutive touches within the row.
  -- Skipping either intermediate prior record breaks the complete physical Memory ledger.
  ("acceptsSameRegisterTouches", fun _ => decide (
      check aliasImage aliasSource publicInput aliasRows = true ∧
      check aliasImage aliasSource publicInput
      (aliasRows.set 4 (7, TraceGenTests.rTypeEventInputs { aliasEvent with prevTsA := 0 })) = false ∧
      check aliasImage aliasSource publicInput
      (aliasRows.set 4 (7, TraceGenTests.rTypeEventInputs { aliasEvent with prevTsB := 0 })) = false)),
  -- A row crossing the 24-bit epoch needs the actual StateBump link to its canonical public end.
  -- The three Memory touches still precede the carry and preserve their original timestamps.
  ("acceptsStateClockCarry", fun _ => decide (
      let clock := 2 ^ 24 - 7
      check image { source with clock := clock } (clockPublic clock) (clockCarry :: clockRows clock) = true ∧
      check image { source with clock := clock } (clockPublic clock) (clockRows clock) = false)),
  -- Source validation checks clock range, while active CPU rows additionally require SP1's
  -- 1-mod-8 clock phase. Shared semantic compiler bounds must account for this profile condition.
  ("clockPhaseNeedsProfile", fun _ => decide (
      checkExecutionSource image { source with clock := 10 } = true ∧
      check image { source with clock := 10 } (clockPublic 10) (clockRows 10) = false)),
  -- The stopped-source clock constraints reject this formerly accepted active ADD. Empty
  -- segments at stopped sources remain valid, as checked by `acceptsEmptySegments`.
  ("rejectsActiveRowsAfterHalt", fun _ => decide (
      check image { source with host.exitCode := some 0 } publicInput baseRows = false)),
  -- An active COMMIT closes the complete installed ledger from nonzero incoming banks,
  -- including the actual CPU handoff, register Memory pairs, both terminals, and every Byte provider.
  ("activeCommitLocalShard", fun _ => decide (
      checkCommit commitTarget commitRows = true)),
  -- Untouched source values need no Memory rows, even below the RAM bus window and at its upper
  -- edge. Removing a touched final record still fails after repairing the boundary ordering chain.
  ("untouchedCommitMemory", fun _ => decide (
      ((commitSource.hostStep? syscallPolicy syscallProgram).map (fun result =>
      (result.1.sail.registers.get? LeanRV64D.Register.x20,
      result.1.sail.memory.read 8, result.1.sail.memory.read 80000,
      result.1.sail.memory.read (2 ^ 48 - 1)))) = some (some 907, 19, 42, 55) ∧
      commitChecks commitTarget (commitRows.take 6 ++ [terminal 5 11] ++ commitRows.drop 8) = (true, false))),
  -- Complete balance rejects changed outgoing words in either bank and missing or duplicate terminals.
  ("rejectsCommitBoundaries", fun _ => decide (
      [checkCommit commitSource.host commitRows,
      checkCommit { commitTarget with deferred := commitTarget.deferred.set 0 0 } commitRows,
      checkCommit commitTarget (commitRows.filter (fun row => row.1 != 88)),
      checkCommit commitTarget (commitRows.filter (fun row => row.1 != 89)),
      checkCommit commitTarget (commitRows ++ commitRows.filter (fun row => row.1 == 88))] =
      [false, false, false, false, false])),
  -- The installed interaction-only public verifier contains no native witness closure.
  ("installedVerifier_exportable", fun _ => decide (
      Witgen.unexportableWitnesses ((hostAssembly commitSource commitTarget).verifierOperations.toFlat) = [])),
  -- An active ECALL closes the actual 61-table ledger with all three nonzero source registers,
  -- its wide State edge, the changed result, and source/final inventories. No syscall row is erased.
  ("activeSyscallLocalShard", fun _ => decide (
      check syscallImage syscallSource syscallPublic (syscallRows 3) = true)),
  -- Missing, duplicated, stale, or corrupted syscall read-back records fail complete AIR checks.
  ("rejectsBrokenSyscallLedger", fun _ => decide (
      [check syscallImage syscallSource syscallPublic ((syscallRows 3).drop 1),
      check syscallImage syscallSource syscallPublic ((syscallRows 3).set 4 (3, finalRecord 0 5 13 4)),
      check syscallImage syscallSource syscallPublic ((syscallRows 3).set 5 (3, finalRecord 6 10 11 7)),
      check syscallImage syscallSource syscallPublic ((syscallRows 3).set 6 (3, finalRecord 11 11 11 8)),
      check syscallImage syscallSource syscallPublic ((syscallRows 3) ++ [(58, (toElements (syscallInput 3)).toList)])] =
      [false, false, false, false, false])),
  -- One refresh per touched register reaches the incoming epoch, even at the largest 24-bit
  -- high clock. The continuation does not need rows for all preceding clock epochs.
  ("acceptsDistantSourceEpochs", fun _ => decide (
      [1, 2 ^ 24 - 1].all (fun epoch =>
      check syscallImage { syscallSource with clock := epoch * 2 ^ 24 + 9 }
      { syscallPublic with
      init_clk_24_32 := (epoch % 256 : ℕ), init_clk_32_48 := (epoch / 256 : ℕ)
      final_clk_24_32 := (epoch % 256 : ℕ), final_clk_32_48 := (epoch / 256 : ℕ) }
      (epochRows epoch)) = true)),
  -- Recorded integration gap: matching a forged HINT_LEN return on both the instruction and final
  -- record still satisfies this AIR, although finite host execution returns three. Host binding must
  -- close this before any local execution-equivalence theorem is claimed.
  ("hintReturnNeedsHostBinding", fun _ => decide (
      check syscallImage syscallSource syscallPublic (syscallRows 4) = true ∧
      ((syscallSource.hostStep? syscallPolicy syscallProgram).map
      (fun output => output.1.sail.registers.get? LeanRV64D.Register.x5)) = some (some 3))),
  -- The complete local AIR accepts HALT at a non-boot source with the largest legacy exit code.
  ("activeHaltLocalShard", fun _ => decide (
      check syscallImage (haltSource 65535) (haltPublic 65535) (haltRows 65535) = true)),
  -- The next exit code is valid for the concrete host but excluded by the legacy row's three
  -- upper-zero assertions. This is a completeness restriction, not an error in host dispatch.
  ("legacyHaltExitRange", fun _ => decide (
      check syscallImage (haltSource 65536) (haltPublic 65536) (haltRows 65536) = false ∧
      (((haltSource 65536).host.run syscallPolicy (haltSource 65536).sail.readContext).map
      (fun execution => execution.effect.state.exitCode)) = some (some 65536))),
  -- HALT's actual register observations and public exit cannot be changed independently.
  ("rejectsForgedHalt", fun _ => decide (
      [check syscallImage { haltSource 65535 with
      sail.registers := (haltSource 65535).sail.registers.insert .x5 1 }
      (haltPublic 65535) (haltRows 65535),
      check syscallImage { haltSource 65535 with
      sail.registers := (haltSource 65535).sail.registers.insert .x11 8 }
      (haltPublic 65535) (haltRows 65535),
      check syscallImage (haltSource 65535) (haltPublic 65534) (haltRows 65535)] =
      [false, false, false])),
  -- The installed assembly rejects active legacy HALT and accepts canonical syscall HALT,
  -- including a code above the legacy range, without a legacy padding companion.
  ("installedHaltExit", fun _ => decide (
      checkInstalledHalt 65535 65535 (installedHaltRows 65535 true) = false ∧
      checkInstalledHalt 65536 65536 (installedHaltRows 65536 false) = true ∧
      checkInstalledHalt 0 0 (installedHaltRows 0 false) = true ∧
      ((haltSource 0).hostStep? syscallPolicy syscallProgram).map (fun result => result.1.host.exitCode) =
      some (some 0))),
  -- Wrong public values, duplicate HALT producers, and a spurious legacy padding producer are
  -- rejected by complete acceptance, including when the genuine exit code is zero.
  ("rejectsInstalledExitForgery", fun _ => decide (
      [checkInstalledHalt 65536 65535 (installedHaltRows 65536 false),
      checkInstalledHalt 0 1 (installedHaltRows 0 false),
      checkInstalledHalt 0 0 (installedHaltRows 0 false ++
      (installedHaltRows 0 false).filter (fun row => row.1 == 58 || row.1 == 64)),
      checkInstalledHalt 0 0 (installedHaltRows 0 false ++
      [(57, List.replicate (size HaltChip.Inputs) 0)])] =
      [false, false, false, false])),
  -- A real HALT-zero cannot be advertised as running or as a different exit code.
  ("rejectsSuppliedExitStatus", fun _ => decide (
      installedChecks (haltSource 0) (haltPublic 0)
      { (haltSource 0).host with exitCode := none } (installedHaltRows 0 false) = (false, true) ∧
      installedChecks (haltSource 0) (haltPublic 0)
      { (haltSource 0).host with exitCode := some 7 } (installedHaltRows 0 false) = (false, true))),
  -- Empty running and stopped shards retain their exact optional exit, including wide codes.
  -- Neither a fabricated HALT-zero nor restarting a stopped host can pass the complete checks.
  ("terminalIdentity", fun _ => decide (
      [checkTerminalIdentity none none,
      checkTerminalIdentity (some 0) (some 0),
      checkTerminalIdentity (some 65536) (some 65536),
      checkTerminalIdentity none (some 0),
      checkTerminalIdentity (some 0) none,
      checkTerminalIdentity (some 65536) (some 0)] =
      [(true, true), (true, true), (true, true), (false, true), (false, true), (false, true)])),
  -- The unguarded local AIR permits SB to overwrite its own instruction byte. Source ROM
  -- validation and fixed Program membership alone do not enforce ROM preservation.
  ("unguardedStoreIntoRom", fun _ => decide (
      check storeRomImage storeRomSource publicInput storeRomRows = true ∧
      storeRomImage.readOnly 65536 = true ∧
      storeRomSource.sail.memory.read 65536 = 0x23 ∧
      Word.toBitVec64 storeRomInput.store_value = 0x00110000)),
  -- An SB that leaves its entire RAM cell unchanged still needs code-write permission.
  -- The unprotected AIR accepts the real row; both the protected AIR and semantic policy reject it.
  ("rejectsSameValueRomStore", fun _ => decide (
      check storeRomImage sameValueRomSource publicInput sameValueRomRows = true ∧
      check storeRomImage sameValueRomSource publicInput sameValueRomRows true = false ∧
      sameValueRomInput.store_value = sameValueRomInput.memory_access.prev_value ∧
      InstructionWrite.check storeRomImage.readOnly
      sameValueRomSource.sail.readContext.register (.STORE (0, .Regidx 1, .Regidx 2, 1)) = false)),
  -- The strengthened full AIR rejects the reproduced store into its own code byte, including
  -- an attempted provider row whose writable query is changed to a protected ROM address.
  ("protectedRejectsStoreIntoRom", fun _ => decide (
      [check storeRomImage storeRomSource publicInput storeRomRows true,
      check storeRomImage storeRomSource publicInput (storeRomRows ++ [permissionRow 65540]) true,
      check storeRomImage storeRomSource publicInput (storeRomRows ++ [(61,
      ((WritePermissionProvider.populate? (p := SP1Prime) storeRomImage 65540).map
      (fun input => (toElements (M := WritePermissionProvider.RowInput)
      ({ input.1 with address := Address.ofNat 65536 }, input.2)).toList)).getD [])]) true] =
      [false, false, false])),
  -- Byte-precise protection permits changing writable data in the other half of the same RAM
  -- cell as code, while requiring a matching permission provider at the actual written address.
  ("protectedPartialStoreBesideRom", fun _ => decide (
      [check storeRomImage besideRomSource publicInput (besideRomRows ++ [permissionRow 65540]) true,
      check storeRomImage besideRomSource publicInput besideRomRows true,
      check storeRomImage besideRomSource publicInput (besideRomRows ++ [permissionRow 65541]) true] =
      [true, false, false])),
  -- Publishing a receipt retains byte-precise permission enforcement. Even an unchanged code
  -- store fails, while a writable byte beside code succeeds only with the matching provider.
  -- This checks the actual permission subsystem; observation endpoint installation is separate.
  ("receiptStoreProtection", fun _ => decide (
      (receiptStore sameValueRomSource sameValueRomInput).1 = true ∧
      ((receiptStore sameValueRomSource sameValueRomInput).2.filter
      (fun entry => entry.1 == "SP1OrdinaryStateReceipt")) =
      [("SP1OrdinaryStateReceipt", [0, 17, 4, 1, 0], 1)] ∧
      [receiptPermission sameValueRomSource sameValueRomInput [],
      receiptPermission sameValueRomSource sameValueRomInput [(permissionRow 65540).2],
      receiptPermission besideRomSource besideRomInput [],
      receiptPermission besideRomSource besideRomInput [(permissionRow 65541).2],
      receiptPermission besideRomSource besideRomInput [(permissionRow 65540).2]] =
      [false, false, false, false, true])),
  -- Adding the permission ledger preserves ordinary non-store and HALT local segments.
  ("protectedNonStores", fun _ => decide (
      check image source publicInput baseRows true = true ∧
      check syscallImage (haltSource 65535) (haltPublic 65535) (haltRows 65535) true = true)),
  -- Endpoint encoding includes the last native byte and excludes the first out-of-range address.
  ("permissionAddressWindow", fun _ => decide (
      ((WritePermissionProvider.populate? (p := SP1Prime) storeRomImage (2 ^ 48 - 1)).isSome,
      (WritePermissionProvider.populate? (p := SP1Prime) storeRomImage (2 ^ 48)).isSome) =
      (true, false))),
  -- Padding in every store table has zero permission demand; stopped-source identities remain valid.
  ("protectedPaddingIdentity", fun _ => decide (
      let rows := identityRows ++
      [(25, List.replicate (size StoreByteChip.Inputs) 0),
      (26, List.replicate (size StoreHalfChip.Inputs) 0),
      (27, List.replicate (size StoreWordChip.Inputs) 0),
      (28, List.replicate (size StoreDoubleChip.Inputs) 0)]
      check image source identityPublic rows true = true ∧
      check image { source with host.exitCode := some 0 } identityPublic rows true = true))]

/-- Shared active ADD fixture for extensions of the same native physical assembly. -/
def addFixture : ProgramImage × ExecutionSnapshot × SP1PublicIO SP1Field × List Row :=
  (image, source, publicInput, baseRows)

/-- Execute actual row programs and fixed lookups, allowing an extension's additional fixed tables. -/
@[expose] def evaluateComponent (image : ProgramImage) (source : ExecutionSnapshot) (component : Component SP1Field)
    (inputs : List SP1Field) (extraLookups : List (FiniteLookup SP1Field)) : Bool × Ledger :=
  evaluate image source component inputs extraLookups

/-- Construct real Byte/Range providers at their stable local-assembly positions. -/
@[expose] def provideBytes := byteProvider

end SP1CleanTest.Core.LocalCore
