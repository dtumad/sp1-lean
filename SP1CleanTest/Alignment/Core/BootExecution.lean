module

meta import SP1Clean.Export.BootSlotProjection
meta import SP1Clean.Export.BootSnapshotCounts
meta import SP1Clean.Export.BootTableRows
meta import ToClean.Air.BalanceScan
meta import ToClean.Air.ChannelChallenges
public import SP1Clean.Export.BootSlotProjection
public import SP1Clean.Export.PrivateFinalMemory
import SP1Clean.Export.BootTableRows
import SP1Clean.Export.BootSnapshotCounts
import ToClean.Air.EnsembleWiring
import ToClean.Air.BalanceScan
import ToClean.Air.ChannelChallenges

/-! # A guest that branches on a private hint and publishes a fixed byte

The zero branch skips one ADDI. Both paths write byte 42 to the public-values
descriptor, declare commitment word zero as 42, and halt successfully.
-/

public section

open Clean

namespace SP1CleanTest.Core.BootExecution

open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.FormalModel SP1Clean.Export

/-- Relocate the two LUI addresses by a page-aligned base for the ELF fixture. -/
@[expose] def guestWords (base : BitVec 32) : List (BitVec 32) := [
  base + 0x00020537, -- lui a0, base + 0x20000 (hint destination)
  0x00100593, -- addi a1, zero, 1
  0x0f100293, -- addi t0, zero, HINT_READ
  0x00000073, -- ecall
  0x00054303, -- lbu t1, 0(a0)
  0x00030463, -- beq t1, zero, +8
  0x04d00393, -- addi t2, zero, 77
  base + 0x000305b7, -- lui a1, base + 0x30000 (output source)
  0x00d00513, -- addi a0, zero, 13
  0x00100613, -- addi a2, zero, 1
  0x00200293, -- addi t0, zero, WRITE
  0x00000073, -- ecall
  0x00000513, -- addi a0, zero, 0
  0x02a00593, -- addi a1, zero, 42
  0x01000293, -- addi t0, zero, COMMIT
  0x00000073, -- ecall
  0x000002b7, -- lui t0, 0 (HALT); the optional ADDI crosses the eight-row boundary
  0x00000073] -- ecall

private def words := guestWords 0

/-- Public claim shared by each path through the branching guest. -/
def claim : BootClaim where
  image := ⟨words.zipIdx.map (fun (word, i) => (BitVec.ofNat 64 (65536 + i * 4), word)), 65536, [(196608, 42)]⟩
  publicInputs := {}
  limits := {InstalledAssembly.fixedProviderPreset with events := words.length}
  exitCode := 0
  output := [42]
  commitments := ⟨(Vector.replicate 8 0).set 0 42, Vector.replicate 8 0, true, false⟩

private def observedLength (c : BootClaim) (inputs : List Bytes) : Option Nat := do
  let (events, target) ← c.run? inputs
  if c.observes target.host events then some events.length else none

example : observedLength claim [[0]] = some 17 := by native_decide
example : observedLength claim [[1]] = some 18 := by native_decide
example : (claim.run? []).isNone := by native_decide
example : observedLength {claim with limits.events := 17} [[0]] = some 17 := by native_decide
example : (({claim with limits.events := 17} : BootClaim).run? [[1]]).isNone := by native_decide
example : (observedLength {claim with output := [41]} [[0]]).isNone := by native_decide
example : (observedLength {claim with exitCode := 1} [[1]]).isNone := by native_decide
example : (observedLength {claim with commitments.commit := false} [[1]]).isNone := by native_decide

/-- One active BEQ row selected from the actual native assembly. -/
structure BranchRow where
  component : Air.Flat.Component (ZMod SP1Prime)
  cells : Array (ZMod SP1Prime)
  selector : Nat

def branchRow? (w : Export.BootExecution.Witness claim) : Option BranchRow := do
  let table ← w.rows.tables.find? (·.component.circuit.name == "sp1.native.branch")
  let input : Var BranchChip.Inputs (ZMod SP1Prime) := varFromOffset BranchChip.Inputs 0
  let .var selector := input.isBeq | none
  let some cells := table.table.find? (fun row => row[selector.index]? == some 1) | none
  return ⟨table.component, cells, selector.index⟩

/-- Compile the branching guest and recover its active BEQ for backend comparisons. -/
@[expose] def compiledBranch? (hint : BitVec 8) : Option BranchRow := do
  branchRow? (← Export.BootExecution.compile? claim [[hint]])

/-- Read the two public State messages from the guest interpreter around its sixth
instruction. The native branch table and its generated cells are independent inputs. -/
@[expose] def branchEndpoints? (hint : BitVec 8) : Option (Array (ZMod SP1Prime)) := do
  let step := ExecutionSnapshot.nextEvent? (Shard.policy SP1Prime claim.image) claim.image.program
  let mut source := claim.boot [[hint]]
  for _ in [:5] do
    source := (← step source).2
  guard (source.pc == claim.image.entry + 20)
  let (.ordinary, target) ← step source | none
  let endpoint (s : ExecutionSnapshot) :=
    ProvableType.toElements ((SP1Clean.TraceGen.StateRecord.canonical s.clock s.pc.toNat).toMessage (p := SP1Prime))
  return (endpoint source).toArray ++ (endpoint target).toArray

/-- Both public State endpoints and every private BEQ cell feed the same arithmetic
program. The active selector rules out a padding row at an identity boundary. -/
@[expose] def BranchRow.transition? (r : BranchRow) : Option (Circuit (ZMod SP1Prime) Unit) := do
  guard r.component.operations.lookups.isEmpty
  let ch := Channels.stateChannel (p := SP1Prime)
  let stateWidth := size Channels.StateMsg
  let cells := varFromOffset (fields r.component.width) (2 * stateWidth)
  let fullWidth := 2 * stateWidth + r.component.width
  let ledger := [((ch.pushed (varFromOffset Channels.StateMsg 0)).toRaw),
    ((ch.pulled (varFromOffset Channels.StateMsg stateWidth)).toRaw)] ++
    Air.Flat.ChannelWiring.row r.component.operations cells
  let balance ← Air.Flat.ChannelWiring.forChannel? fullWidth ch.toRaw ledger
  let selector ← cells.toArray[r.selector]?
  return do
    Circuit.assertZero (selector - 1)
    assertion (Air.Flat.RowConstraints.assertions r.component.width r.component.operations.constraints) cells
    assertion balance (varFromOffset (fields fullWidth) 0)

@[expose] def BranchRow.program (r : BranchRow) : Circuit (ZMod SP1Prime) Unit :=
  (Air.Flat.RowConstraints.assertions r.component.width r.component.operations.constraints).main
    (varFromOffset (fields r.component.width) 0)

@[expose] def BranchRow.forged (r : BranchRow) : Array (ZMod SP1Prime) := r.cells.setIfInBounds r.selector 2

private def checkBranch (w : Export.BootExecution.Witness claim) : Bool := Id.run do
  let some r := branchRow? w | return false
  let ops := r.program.operations r.component.width
  let holds (cells : Array (ZMod SP1Prime)) :=
    ops.constraints.all fun e => e.eval (.fromArray cells (.empty _)) == 0
  return ops.lookups.isEmpty && ops.interactions.isEmpty && holds r.cells && !holds r.forged

/-- Public slot budget for this guest's 130 tables. The sparse byte, memory-boundary
and cumulative-resource tables need more than the 32 slots reserved for other tables. -/
@[expose] def slotBudget : Vector Nat 130 := Vector.ofFn fun i =>
  if i.val = 111 then 512 else if i.val = 60 || i.val = 97 then 128
  else if i.val = 54 || i.val = 98 then 64 else 32

/-- Mutations of the sparse opening and of the original native cells, used by
both the executable regression and the independent ArkLib arithmetic fixture. -/
structure MemoryCase where
  name : String
  opening : FinalMemoryChange.Opening 8 (ZMod SP1Prime)
  cells : Array (ZMod SP1Prime)
  accepted : Bool

@[expose] def memoryCases? (regs ram : Air.Flat.SlotEnsemble.Block (ZMod SP1Prime))
    (opening : FinalMemoryChange.Opening 8 (ZMod SP1Prime)) (cells : Array (ZMod SP1Prime)) :
    Option (List MemoryCase) := do
  let bumpWord (e : FinalMemoryChange.Entry (ZMod SP1Prime)) :=
    (e.1, e.2.set 0 (e.2[0] + 1))
  let first := opening[0]
  guard (first.1.1 == 1 && opening[7].1.1 == 0)
  let mutate (b : Air.Flat.SlotEnsemble.Block (ZMod SP1Prime)) (isRam occupied : Bool) := do
    let port ← PrivateFinalMemory.port? b.component isRam
    let .var limb := port.2[0] | none
    let rows := eval (Environment.fromArray cells (.empty _)) (PrivateFinalMemory.receipts b port)
    let i ← if occupied then rows.toList.findIdx? (fun r => r.1.1 == 1)
      else (List.range b.capacity).find? (fun j => cells[b.offset + j]? == some 0)
    let idx := b.offset + b.capacity + i * b.component.width + limb.index
    let old ← cells[idx]?
    return cells.set! idx (old + 1)
  let regCells ← mutate regs false true
  let ramCells ← mutate ram true true
  let vacant ← mutate ram true false
  let extra := FinalMemoryChange.live (p := SP1Prime) (.ram 0x80000,37)
  return [⟨"honest",opening,cells,true⟩, ⟨"unused-ram-cell",opening,vacant,true⟩,
    ⟨"changed-opening-word",opening.set 0 (bumpWord first),cells,false⟩,
    ⟨"omitted-change",opening.set 0 (FinalMemoryChange.encodeSlot none),cells,false⟩,
    ⟨"unfinalized-address",opening.set 7 extra,cells,false⟩,
    ⟨"changed-register-cell",opening,regCells,false⟩,
    ⟨"changed-ram-cell",opening,ramCells,false⟩]

private def checkPhysicalMemory {c : BootClaim} (w : Export.BootExecution.Witness c)
    (cells : Array (ZMod SP1Prime)) : Bool := Id.run do
  let s := c.image.memorySnapshot
  let some slots := s.openPatch? w.target.sail.memorySnapshot 8 | return false
  let bs := PrivateFinalMemory.bootLayout s slotBudget
  let some regs := bs[3]? | return false
  let some ram := bs[4]? | return false
  let some wires := PrivateFinalMemory.wires? regs ram | return false
  let some cases := memoryCases? regs ram (slots.map FinalMemoryChange.encodeSlot) cells | return false
  if (PrivateFinalMemory.bootCircuit? c slotBudget 8 cells.size).isNone ||
      (PrivateFinalMemory.bootCircuit? c slotBudget 8 (PrivateFinalMemory.blockEnd ram - 1)).isSome then return false
  let observed (xs : Array (ZMod SP1Prime)) :=
    (eval (Environment.fromArray xs (.empty _)) wires).toList
  return s.checkFinal w.target.sail.memorySnapshot (FinalMemoryChange.nativeRecords (observed cells)) &&
    cases.all (fun c => FinalMemoryChange.checkAgreement s c.opening.toList (observed c.cells) == c.accepted)

/-- Reopen the whole native assignment for either guest image. An eight-slot ADDI
budget must reject the longer path before packing any of its rows. -/
def checkAtBudget {c : BootClaim} (opened : Export.BootExecution.OpenedWitness c)
    (addiHeight : Nat) (submitted : Export.BootExecution.SlotWitness c slotBudget) : Bool := Id.run do
  let w := opened.native
  let ctx := Export.BootExecution.context c w.hints w.target
  let cap := Export.BootExecution.capacities ctx slotBudget
  let some addis := w.rows.tables.find? (·.component.circuit.name == "sp1.native.addi") | return false
  let ens := Export.NativeShard.SpatialReads.Payload.assembly ctx
  if !(ens.interactionCounts cap.toList).all (fun p => (Balance.logUp (F := SP1Field)).fits p.2) then return false
  let some index := w.rows.tables.findIdx? (·.component.circuit.name == "sp1.native.addi") | return false
  if hi : index < 130 then
    let smaller := Export.BootExecution.capacities ctx (slotBudget.set index 8)
    if decide (Air.Flat.SlotEnsemble.Fits w.rows smaller) != (addiHeight ≤ 8) then return false
  else return false
  let env := Environment.fromArray submitted.cells.toArray (.empty _)
  let decoded := submitted.physical
  let raw := opened.physical
  return addis.table.length == addiHeight && decoded.tables == raw.tables &&
    decoded.heights.toList == raw.heights.toList &&
    toElements (Air.Flat.SlotEnsemble.header SP1PublicIO env) == toElements w.rows.publicInput &&
    checkPhysicalMemory w submitted.cells.toArray

private def opensAtBudget (opened : Export.BootExecution.OpenedWitness claim) (addiHeight : Nat) : Bool :=
  let ctx := Export.BootExecution.context claim opened.hints (opened.endpoint.snapshot claim)
  let cap := Export.BootExecution.capacities ctx slotBudget
  if fit : Air.Flat.SlotEnsemble.Fits opened.rows cap then
    checkAtBudget opened addiHeight (opened.toSlots slotBudget fit)
  else false

/-- An empty occupied buffer and a single zero byte publish the same padded word.
The installed metadata lookup still distinguishes the two lengths and the tail. -/
private def checkNodeLength (w : Export.BootExecution.Witness claim) : Bool := Id.run do
  let ctx := Export.BootExecution.context claim w.hints w.target
  let t := (Export.BootExecution.hintNodeSlot ctx).table w.rows
  let nodes := StaticTable.payloadPorts HintQueue.NodeRecord t
  let some (r,_) := nodes.find? (fun e => e.2 != 0) | return false
  let test := fun (q : HostHintQueue.PrivateSource.Input 2 8 (ZMod SP1Prime)) (r : HintQueue.NodeRecord (ZMod SP1Prime)) =>
    decide ((HostHintQueue.PrivateSource.nodeLookup 2 8).Spec (q,r))
  let q := (w.hintSource 2 8 4).1
  let empty := HostHintQueue.PrivateSource.pack 2 8 [[]]
  let absent := HostHintQueue.PrivateSource.pack 2 8 []
  let emptyNode := {r with length := 0}
  return test q r && !test empty r && test empty emptyNode && !test absent emptyNode &&
    !test q {r with tail := r.pointer}

/-- Every eligible interval at the installed target RAM slot has the exact maximal
boundaries of the patched image. Padding, altered values and noncanonical byte encodings
exercise the signed publication interface on the same data. -/
private def checkRamProvider (w : Export.BootExecution.OpenedWitness claim) : Bool := Id.run do
  let ctx := Export.BootExecution.context claim w.hints (w.endpoint.snapshot claim)
  let table := (Export.BootExecution.targetMemorySlot ctx true).table w.rows
  if (Export.BootExecution.targetMemorySlot ctx true).index.val != 97 then return false
  let input := varFromOffset (ProvablePair (StaticTable.Entry MemoryIntervalRow) field) (F := ZMod SP1Prime) 0
  let s := claim.image.memorySnapshot
  let edits := w.endpoint.entries
  let ports := table.table.map fun cells => eval (Environment.fromArray cells (.empty _)) input
  let some active := ports.find? (fun x => x.1.eligible == 1) | return false
  let row := active.1.payload
  let bad := {active.1 with payload.value := row.value + 256}
  let flipped := {row with value := row.value + 1}
  return ports.all (fun x => PrivateFinalMemory.checkRamPort s edits x.1 x.2 &&
      (x.1.eligible != 1 || PrivateFinalMemory.checkRamRow s edits x.1.payload)) &&
    PrivateFinalMemory.checkRamPort s edits active.1 (-1) &&
    !PrivateFinalMemory.checkRamPort s edits {active.1 with eligible := 0} (-1) &&
    PrivateFinalMemory.checkRamPort s edits bad 0 && !PrivateFinalMemory.checkRamPort s edits bad 1 &&
    !PrivateFinalMemory.checkRamRow s edits flipped && !PrivateFinalMemory.checkRamRow s edits {row with upper := row.lower}

/-- Project the real byte lookups on both guest paths and check their signed balance.
Mutate a single byte lane and split a funded count between duplicate publications. -/
private def checkRamBalance (w : Export.BootExecution.OpenedWitness claim) : Bool := Id.run do
  let ctx := Export.BootExecution.context claim w.hints (w.endpoint.snapshot claim)
  let cells := ((Export.BootExecution.targetCheckSlot ctx true).table w.rows).table
  let published := BootRamLedger.ofWitness w
  let (msg,weight) :: rest := published | return false
  let capacity := cells.length + 1
  let accepts := (BootRamBalance.circuit 4 capacity).Spec
  let some (ps,rs) := BootRamBalance.pack? 4 capacity published cells | return false
  let some lane := (List.finRange (8*capacity)).find? (fun i => rs[i.val].2 != 0) | return false
  let some split := BootRamBalance.pack? 4 capacity ((msg,weight+1) :: (msg,-1) :: rest) cells | return false
  let pull := rs[lane.val]
  return decide (accepts (ps,rs)) && decide (accepts split) && !decide (accepts (ps,rs.set lane.val (pull.1,0))) &&
    !decide (accepts (ps,rs.set lane.val ({pull.1 with eligible := 0},pull.2))) &&
    (BootRamBalance.pack? 0 capacity published cells).isNone &&
    (BootRamBalance.pack? 4 (cells.length-1) published cells).isNone

/-- The raw checker reconstructs RAM from the image on both paths. A sparse but false write
to an untouched word, deletion of a required word and a redundant source value all fail. -/
private def checkRamOpening (h : Export.BootExecution.HintOpening 2 8 4) : Bool := Id.run do
  let words := h.endpoint.ram
  let original := claim.image.memorySnapshot.read (.ram 0)
  let replace := fun edits => { h with endpoint.ram := edits }
  let some (_,target) := claim.run? (h.suffix claim) | return false
  let changed := match words with
    | [] => [(0,original + 1)]
    | _ :: rest => rest
  return (h.endpoint.snapshot claim).equivalent target &&
    !(replace ((0,original) :: words)).check claim && !(replace changed).check claim &&
    !h.check {claim with exitCode := claim.exitCode + 1} &&
    !h.check {claim with output := claim.output ++ [1]}

/-- The native residual delegates only the register channel. Its count mutation passes
the residual alone and fails the public 32-reader arithmetic assertion. -/
private def checkRegisterBalance (w : Export.BootExecution.Witness claim) (h : Export.BootExecution.HintOpening 2 8 4) : Bool := Id.run do
  let rows := h.registerRows claim
  let some reads := Export.BootRegisterBalance.pack? 32 h.registerReaderCells | return false
  let some i := (List.finRange 32).find? (fun j => reads[j.val].2 != 0) | return false
  let intact := (Export.BootRegisterBalance.circuit 32).Spec
  let edited := {h with registerCounts := h.registerCounts.set 0 (h.registerCounts[0]+1)}
  let changed := edited.registerRows claim
  let ram := (Export.BootExecution.targetMemorySlot (Export.BootExecution.context claim w.hints w.target) true).table w.rows
  let (port,weight) :: tail := h.ramPorts | return false
  let some unpaidRam := BootRamLedger.restore? claim h.endpoint ((port,weight+1) :: tail) (.empty _) | return false
  let residual := h.checkRestoredOn claim w.hintTables
  return h.registerReaderCells.length == 8 && (Export.BootRegisterBalance.pack? 7 h.registerReaderCells).isNone &&
    residual rows ram BootRegisterBalance.remaining && residual changed ram BootRegisterBalance.remaining &&
    !residual rows unpaidRam BootRegisterBalance.remaining &&
    residual changed unpaidRam BootSnapshotRelease.remaining && !edited.check claim &&
    decide (intact (rows,reads)) && decide (intact (rows,reads.reverse)) &&
    !decide (intact (changed,reads)) && !decide (intact (rows,reads.set i.val (reads[i.val].1,0)))

/-- Inspect the native omissions in registry order and run the reduced verifier on the
restored guest rows. Removing the observed ECALLs or changing a Byte count must invalidate the opening. -/
private def checkProviderRows (w : Export.BootExecution.Witness claim) (h : Export.BootExecution.HintOpening 2 8 4) : Bool := Id.run do
  let ctx := Export.BootExecution.context claim w.hints w.target
  let ram := (Export.BootExecution.targetMemorySlot ctx true).table w.rows
  let verify (opening : Export.BootExecution.HintOpening 2 8 4) :=
    let suffix := opening.suffix claim
    let target := opening.endpoint.snapshot claim
    let installed := Export.BootExecution.context claim suffix target
    opening.checkRestoredWith claim w.hintTables (opening.registerRows claim) ram fun rows =>
      let localChecks := BootTableRows.remaining installed rows
      let omitted (selected : String → Bool) := rows.tables.zipIdx.filterMap fun (t,i) => if selected t.component.circuit.name then none else some i
      let providersAndReaders := [86,87,94,95,96,97,123]
      let count := BootSnapshotRelease.snapshotCount installed rows
      let ledger := rows.interactions
      let exactCounts := [false,true].all fun isRam =>
        let name := NativeShard.SpatialReads.SnapshotMembership.name true isRam
        count name == ledger.countP (fun i => i.channel.name == name)
      exactCounts && omitted (BootProviderRows.remaining installed rows) == providersAndReaders &&
        omitted (BootTableRows.remaining installed rows (InstructionChipId.all.map .instruction)) == (List.range' 7 25 ++ providersAndReaders) &&
        omitted localChecks == (List.range' 7 52 ++ [64,65,82,83] ++ providersAndReaders) &&
        BootSnapshotRelease.checkRows claim suffix target rows localChecks
  let i := (BootTableRows.position (.byteProvider 0)).val
  let cells := h.remaining[i]'(by change 32 < 125; decide)
  let first :: tail := cells | return false
  let .var count := (varFromOffset ByteChip.PairInputs (F := ZMod SP1Prime) 0).multiplicity | return false
  let some old := first[count.index]? | return false
  let changed := first.setIfInBounds count.index (old + 1) :: tail
  return verify h && !verify {h with remaining := h.remaining.set 58 []} &&
    !verify {h with remaining := h.remaining.setIfInBounds i changed}

/-- The complete boot opening preserves signed redistribution on authentic payloads. Changing
the FIFO, a funded channel or an intermediate sum, or removing the ECALL table, fails. -/
private def checkHintOpening (opened : Export.BootExecution.OpenedWitness claim) : Bool := Id.run do
  let w := opened.native
  let h := opened.toHintOpening 2 8 4
  let (interval,weight) :: ram := h.ramPorts | return false
  let ineligible := {interval with eligible := 0}
  let withRam ps := ({h with ramPorts := ps}).check claim
  let x := h.source
  let other := if w.hints == [[0]] then [[1]] else [[0]]
  let forged := {h with source.fifo := (HostHintQueue.PrivateSource.pack 2 8 other,x.fifo.2)}
  let cells := h.remaining[58]
  let calls := Export.NativeShard.SpatialReads.callsOfRows cells
  let missing := {h with remaining := h.remaining.set 58 []}
  let reordered := {h with remaining := h.remaining.set 58 cells.reverse}
  let noCommit := {claim with commitments.commit := false}
  let extraDeferred := {claim with commitments.commitDeferred := true}
  let changeTotal (i : Fin 2) :=
    let total := x.fifo.2[i.val]
    {h with source.fifo := (x.fifo.1,x.fifo.2.set i.val (total.set 0 (total[0] + 1)))}
  let initial := x.nodes[0]
  let nodes := (x.nodes.set 0 (initial.1,initial.2 + 1)).set 1 (initial.1,-1)
  let root := x.suffixes[0].1
  let suffixes := (x.suffixes.set 2 (root,1)).set 3 (root,-1)
  let redistributed := {h with source.nodes := nodes, source.suffixes := suffixes}
  return checkNodeLength w && checkRamOpening h && checkRegisterBalance w h && checkProviderRows w h && h.check claim && h.check {claim with publicInputs.hints := w.hints} &&
    claim.observesCalls w.target.host (calls.reverse ++ calls) &&
    reordered.check claim && !h.check noCommit && !h.check extraDeferred &&
    h.ramPorts.length == (if w.hints == [[0]] then 1 else 2) && !withRam ram && !withRam ((interval,weight+1) :: ram) &&
    withRam ((interval,weight + 1) :: (interval,-1) :: ram) && withRam ((ineligible,0) :: h.ramPorts) &&
    !withRam ((ineligible,1) :: (ineligible,-1) :: h.ramPorts) &&
    redistributed.check claim &&
    !(changeTotal 0).check claim && !(changeTotal 1).check claim &&
    !({h with source.nodes := x.nodes.set 0 (initial.1,initial.2+1)}).check claim &&
    !({h with source.suffixes := x.suffixes.set 2 (root,1)}).check claim &&
    !forged.check claim && !missing.check claim && !h.check {claim with publicInputs.hints := other} &&
    (w.hintSource? 0 8 4).isNone && (w.hintSource? 2 0 4).isNone && (w.hintSource? 2 8 0).isNone

private def checkLedger (ch : RawChannel (ZMod SP1Prime)) (cap : Nat)
    (rows : List (Interaction (ZMod SP1Prime))) : Bool := Id.run do
  let some input := Air.Flat.LogUpCircuit.pack? ch cap rows | return false
  let challenge (i : Fin (ch.arity + 1)) : ZMod SP1Prime := if i = 0 then 1031 else i.val + 3
  if Air.Flat.LogUpCircuit.Fingerprint.check input challenge != 0 then return false
  if ch.name != "SP1Byte" then return true
  if h : 0 < cap then
    let t := Air.Flat.LogUpCircuit.Fingerprint.prefixes input challenge
    let changed := (input.1, input.2.set 0 (input.2[0] + 1))
    let unitFactor (i : Fin (ch.arity + 1)) : ZMod SP1Prime := if i = 0 then 1 else 0
    return cap == 25004 && t[cap].1 == 0 && Air.Flat.LogUpCircuit.Fingerprint.check changed unitFactor == 1
  return false

/-- Scan every registered channel at its public capacity using the complete physical
interactions. Both branches exercise the large byte ledger and its prefix opening. -/
private def checkChannelScans (w : Export.BootExecution.Witness claim) : Bool :=
  let ctx := Export.BootExecution.context claim w.hints w.target
  let ens := Export.NativeShard.SpatialReads.Payload.assembly ctx
  let rows := w.rows.interactions
  (ens.interactionCounts slotBudget.toList).all fun (ch, count) =>
    checkLedger ch count (rows.filter (·.channel.name == ch.name))

/-- A common eight-slot opening reconstructs both native endpoints. The physical
producer block starts at slot eight even when fewer keys change. -/
private def checkFinalMemory (w : Export.BootExecution.Witness claim) (count : Nat) : Bool := Id.run do
  let s := claim.image.memorySnapshot
  let t := w.target.sail.memorySnapshot
  let some slots := s.openPatch? t 8 | return false
  let some first := slots[0] | return false
  let some input := w.finalMemoryInput? 8 64 | return false
  let producers := w.finalMemoryProducers
  let encode := fun (entries : Vector (Option (MemLoc × BitVec 64)) 8) =>
    FinalMemoryChange.input? s entries 64 producers
  let omitted := encode (slots.set 0 none)
  let key := first.1
  return (s.patch t).length == count && (s.applyPatch (slots.toList.filterMap id)).equivalent t &&
    (s.openPatch? t (count - 1)).isNone && (w.finalMemoryInput? 8 (producers.length - 1)).isNone &&
    (input.2.toList.take 8) == List.replicate count (-1) ++ List.replicate (8 - count) 0 &&
    decide (Air.Flat.LogUpCircuit.Balanced input) && omitted.any (fun i => !decide (Air.Flat.LogUpCircuit.Balanced i)) &&
    (encode (slots.set 7 (some first))).isNone && (encode (slots.set 0 (some (key,s.read key)))).isNone

/-- Both paths must fit the same 256-slot State ledger, with at least one real
transition. Changing a single signed weight must disrupt its message class. -/
private def checkState (addiHeight : Nat) (opened : Export.BootExecution.OpenedWitness claim) : Bool := Id.run do
  let w := opened.native
  let channel := (Channels.stateChannel (p := SP1Prime)).toRaw
  let some input := Air.Flat.LogUpCircuit.ofWitness? w.rows channel 256 | return false
  let tampered := (input.1, input.2.set 0 (input.2[0] + 1))
  return opened.endpoint.ram.length == (if addiHeight = 8 then 0 else 1) &&
    w.check && checkRamProvider opened && checkRamBalance opened && checkHintOpening opened && checkFinalMemory w (if addiHeight = 8 then 2 else 5) &&
    checkChannelScans w && opensAtBudget opened addiHeight && checkBranch w && input.2.any (· != 0) && decide (Air.Flat.LogUpCircuit.Balanced input) &&
    !decide (Air.Flat.LogUpCircuit.Balanced tampered)

/-- Compile each trace, check its physical rows and inspect its public-capacity State ledger. -/
def checks : List (String × (Unit → Bool)) :=
  [("zero-hint", fun _ => (Export.BootExecution.compileOpened? claim [[0]]).any (checkState 8)),
   ("nonzero-hint", fun _ => (Export.BootExecution.compileOpened? claim [[1]]).any (checkState 16))]

end SP1CleanTest.Core.BootExecution
