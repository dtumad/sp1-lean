/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.ElfBoot
import SP1Clean.Export.ShardMemoryFreshness
public import SP1Clean.Export.BootEditWitness
public import SP1CleanTest.Alignment.Core.BootExecution

/-! # Two private paths through one supervisor ELF

The loader constructs both ROM and initial memory from the same bytes. A private
HINT_READ decides whether to skip one ADDI. Both paths publish byte 42 and commit
the same native word. Both submissions pass the same public layout checks.
The separate BootPublic proofs connect this decision procedure to the
public ArkLib relation without linking the adapter into the native runner.
-/

public section

open Clean

namespace SP1CleanTest.Core.BootElf

open SP1Clean SP1Clean.Semantics SP1Clean.FormalModel

private def little (width value : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat (value >>> (8 * i))

private def words := BootExecution.guestWords 0x78000000

/-- ELF64 RISC-V executable with two PT_LOAD segments and no section table.
The scratch word at 0x78020000 stays unallocated until HINT_READ. -/
private def file (entry : Nat) (codeWords : List (BitVec 32) := words) : ByteArray :=
  let header := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    little 2 2 ++ little 2 0xf3 ++ little 4 1 ++ little 8 entry ++ little 8 64 ++
    little 8 0 ++ little 4 0 ++ little 2 64 ++ little 2 56 ++ little 2 2 ++ little 6 0
  let load := fun flags offset address size =>
    little 4 1 ++ little 4 flags ++ little 8 offset ++ little 8 address ++
      little 8 address ++ little 8 size ++ little 8 size ++ little 8 4
  let code := codeWords.flatMap fun word => little 4 word.toNat
  let start := 64 + 2 * 56
  let text := load 5 start entry code.length
  let data := load 4 (start + code.length) 0x78030000 1
  ⟨(header ++ text ++ data ++ code ++ [42]).toArray⟩

/-- Public file, inputs, bounds and observations for both private hints. -/
def claim : ElfBootClaim where
  file := file 0x78000000
  publicInputs := {}
  limits := {Export.InstalledAssembly.fixedProviderPreset with events := 18}
  exitCode := 0
  output := [42]
  commitments := BootExecution.claim.commitments

/-- Only the event limit changes for this guest. The loader and its byte arrays
are irrelevant when establishing the public budget. -/
theorem claim_limits :
    claim.limits = {Export.InstalledAssembly.fixedProviderPreset with events := 18} := by
  unfold claim
  rfl

-- Distinguish compilation failure from an invalid compiler output.
private def checked? (c : ElfBootClaim) (hints : List Bytes) : Option Bool :=
  (Export.ElfBoot.compile? c hints).map (Export.ElfBoot.check c)

-- Reject both a well-formed ELF outside the supervisor address range and the
-- same file missing its last data byte. The data segment must stay out of ROM.
private def checkLoader (_ : Unit) : Bool := Id.run do
  let some c := claim.resolve? | return false
  let low := {claim with file := file 0x10000}
  let short := {claim with file := claim.file.extract 0 (claim.file.size - 1)}
  return c.image.entry == 0x78000000 && c.image.rom.map Prod.snd == words &&
    c.image.memorySnapshot.memory.read 0x78030000 == 42 &&
    low.resolve?.isNone && short.resolve?.isNone && (checked? short [[0]]).isNone

-- A 17-event limit must allow the last HALT on one path and exclude it on
-- the other. A missing hint or an altered public observation invalidates boot.
private def checkBudget (_ : Unit) : Bool :=
  let tight := {claim with limits.events := 17}
  checked? tight [[0]] == some true && (checked? tight [[1]]).isNone &&
    (checked? claim []).isNone && (checked? {claim with output := [41]} [[0]]).isNone &&
    (checked? {claim with commitments.commit := false} [[1]]).isNone

-- Supply the same eight symbolic pulls for both paths. Only their active
-- entries count toward the guard. Removing the first demand breaks balance.
private def checkDemand {c : BootClaim} (w : Export.BootExecution.Witness c)
    (values : FinalMemoryChange.Opening 8 (ZMod SP1Prime)) (expected : Nat) : Bool := Id.run do
  let src := c.image.memorySnapshot
  let wires : Var (FinalMemoryChange.Opening 8) (ZMod SP1Prime) := varFromOffset (FinalMemoryChange.Opening 8) 0
  let env := Environment.fromArray (toElements (M := FinalMemoryChange.Opening 8) values).toArray (.empty _)
  let pulls := (Export.BootChangePorts.ports wires).map (AbstractInteraction.eval env)
  let producers := w.finalMemoryProducers
  let live := Export.BootChangePorts.count values
  return pulls.length == 8 && live == expected && live == (src.changes w.target.sail.memorySnapshot).length &&
    decide (live + producers.length < SP1Prime) && Air.Flat.checkLogUpBalance (pulls ++ producers) &&
    !Air.Flat.checkLogUpBalance (pulls.tail ++ producers)

/-- All physical and edit slots are chosen before reading either private hint. -/
@[expose] def layout : Export.BootExecution.Layout := ⟨BootExecution.slotBudget, 8, ⟨2, 1⟩⟩

-- Use the actual public-input layout so that the mutations follow any
-- future field reordering.
private def changed? {n : Nat} (cells : Vector (ZMod SP1Prime) n)
    (field : Expression (ZMod SP1Prime)) : Option (Vector (ZMod SP1Prime) n) := do
  let .var v := field | none
  let x ← cells[v.index]?
  return cells.setIfInBounds v.index (x + 1)

-- Change a value on a real occupied row nobody reads. Channel balance alone
-- would accept the mutation at multiplicity zero in either final bank.
private def unusedValue? {n : Nat} (c : BootClaim) (cells : Vector (ZMod SP1Prime) n)
    (ram : Bool) : Option (Vector (ZMod SP1Prime) n) := do
  let ctx := Export.BootExecution.context c [] (c.boot [])
  let caps := Export.BootExecution.capacities ctx layout.tables
  let blocks : List (Air.Flat.SlotEnsemble.Block (ZMod SP1Prime)) :=
    Air.Flat.SlotEnsemble.blocks (Export.NativeShard.SpatialReads.Payload.assembly ctx) caps
  let some b := blocks[Export.WriteMixedFixedResources.position (.final ram)]? | none
  let payload := if ram then size MemoryIntervalRow else size RegisterSnapshotRow
  let field := if ram then payload - 1 else 1
  let env := Environment.fromArray cells.toArray (.empty _)
  (List.finRange b.capacity).findSome? fun i => do
    let row := b.input.2[i]
    let eligible : Expression (ZMod SP1Prime) ← row.toArray[payload]?
    let count : Expression (ZMod SP1Prime) ← row.toArray[payload + 1]?
    guard (b.input.1[i].eval env == 1 && eligible.eval env == 1 && count.eval env == 0)
    changed? cells (← row.toArray[field]?)

private def checkPath (c : BootClaim) (width : Nat) (hint : BitVec 8) (events height edits : Nat)
    (changes : List (RamCell × BitVec 64)) : Bool := Id.run do
  let some (target, w) := Export.BootExecution.compileTrace? c [[hint]] | return false
  let some encoded := Export.BootExecution.packEdits? layout target w | return false
  let broken := { encoded with advice := { encoded.advice with
    source := (encoded.advice.source.1, encoded.advice.source.2.setIfInBounds 0 1) } }
  let short := { layout with advice.queue := 1 }
  unless !broken.check && encoded.hints == [[hint]] &&
      (Export.BootExecution.packEdits? short target w).isNone do return false
  let raw := w.physical
  let truncated := {raw with tables := raw.tables.dropLast}
  let wrongHeights := {raw with heights := raw.heights.setIfInBounds 0 UInt64.size}
  unless w.hints == [[hint]] && w.events.length == events && w.endpoint.ram == changes &&
      w.native.check && raw.check && !truncated.check && !wrongHeights.check do return false
  let slots := encoded.packed
  let ctx := Export.BootExecution.context c slots.hints slots.target
  let caps := Export.BootExecution.capacities ctx BootExecution.slotBudget
  let ens := Export.NativeShard.SpatialReads.Payload.assembly ctx
  let some first := (Air.Flat.SlotEnsemble.blocks ens caps).head? | return false
  let some unused := unusedValue? c encoded.cells false | return false
  let some interval := unusedValue? c encoded.cells true | return false
  let badRegister := {encoded with cells := unused}
  let badRam := {encoded with cells := interval}
  let badMask := {encoded with cells := encoded.cells.setIfInBounds first.offset 2}
  let some x := encoded.cells[0]? | return false
  let badHeader := {encoded with cells := encoded.cells.setIfInBounds 0 (x + 1)}
  let header : Var SP1PublicIO (ZMod SP1Prime) := varFromOffset SP1PublicIO 0
  let some pc := changed? encoded.cells header.final_pc0 | return false
  let some clock := changed? encoded.cells header.final_clk_0_16 | return false
  let badPC := {encoded with cells := pc}
  let badClock := {encoded with cells := clock}
  let badZero := {encoded with edits := encoded.edits.setIfInBounds 7 (FinalMemoryChange.live (.reg 0, 9))}
  let duplicate := {encoded with edits := encoded.edits.setIfInBounds 7 encoded.edits[0]}
  return slots.cells.toArray.size == width && encoded.check && !badMask.check && !badHeader.check &&
    slots.endpoint.registers.pc == w.endpoint.registers.pc && slots.endpoint.clock == w.endpoint.clock &&
    badPC.packed.endpoint.registers.pc == w.endpoint.registers.pc && !badPC.check &&
    badClock.packed.endpoint.clock != w.endpoint.clock && !badClock.check &&
    !badZero.check && !duplicate.check && !badRegister.check && !badRam.check &&
    slots.endpoint.ram == changes &&
    checkDemand w.native encoded.edits edits && BootExecution.checkAtBudget w height slots

-- Resolve once. Ignoring the private suffix would collapse the event counts,
-- padded ADDI heights and distinct sparse RAM patches checked here.
private def checkBranches (_ : Unit) : Bool := Id.run do
  let some c := claim.resolve? | return false
  unless decide (layout.Safe c) do return false
  let width := Export.BootExecution.cellCount c BootExecution.slotBudget
  return checkPath c width 0 17 8 2 [] &&
    checkPath c width 1 18 16 5 [(BitVec.ofNat 61 (0x78020000 / 8), 1)]

open Export.NativeShard.SpatialReads.Payload in
-- Place an empty record before execution and between HINT_READ and LBU,
-- then skip beyond HALT. Reversing the shards puts LBU before HINT_READ.
-- Repeating the first active group writes the hint twice before LBU. A
-- zero refresh timestamp preserves freshness and breaks raw chronology.
private def checkHintHandoffs (guest : ElfBootClaim) (hint : BitVec 8) (fresh : Bool) : Bool := Id.run do
  let some c := guest.resolve? | return false
  let some (events,target) := c.run? [[hint]] | return false
  let ctx := Export.BootExecution.context c [[hint]] target
  let some pieces := partition? ctx events [0,4,0,3,100,0] | return false
  let some batches := stockBatches? c.image pieces | return false
  let some inputs := (localMemorySchedule pieces).mapM
    (fun p => localMemoryInput? c.image p.1 p.2) | return false
  let activity := collectActivity batches.flatten
  let repeated := inputs.modify 1 fun row => {row with groups := row.groups ++ row.groups}
  let mutated := inputs.modify 1 fun row =>
    {row with refresh := row.refresh.modify 0 fun (k,v,_) => (k,v,0)}
  return freshHintDestinations c.image inputs == fresh && !freshHintDestinations c.image inputs.reverse &&
    !freshHintDestinations c.image repeated && freshHintDestinations c.image mutated == fresh &&
    checkInitializers c.image activity inputs && checkRetirementHistory c.image activity inputs &&
    !checkInitializers c.image activity inputs.reverse &&
    checkInitializers c.image activity mutated && !checkRetirementHistory c.image activity mutated

open Export.NativeShard.SpatialReads.Payload StockGlobalInteraction in
-- All three checks use the same image, hint suffix and execution. The released
-- tracer posts no local edge for the hint itself. Its first CPU load therefore
-- requests (1,0) where program setup supplied (42,0). The curve scan succeeds
-- as a sequence of additions, yet ends away from the required offset.
private def loadedHintMismatch (guest : ElfBootClaim) : Bool := Id.run do
  let hints := [[(1 : BitVec 8)]]
  let some c := guest.resolve? | return false
  unless (Export.ElfBoot.compile? guest hints).isSome do return false
  let some w := compileElfCore? guest .base hints [] .packed #v[3,5,7,11] | return false
  unless checkSubmitted c.image c.commitments w.target (c.boot hints) w.shards do return false
  let pieces := w.shards.map SubmittedShard.piece
  let some batches := stockBatches? c.image pieces | return false
  let some rows := localMemoryRows? c.image pieces | return false
  let key := 0x78030000
  let activity := collectActivity batches.flatten
  let some inputs := (localMemorySchedule pieces).mapM
    (fun p => localMemoryInput? c.image p.1 p.2) | return false
  let origin := memoryOrigin c.image activity key
  let some pair := rows.flatten.find? (fun edge => edge.1.key == key) | return false
  let setup := StockProgramSetup.messages c.image none
  let traffic := List.zipWith ofMemory rows w.chunks
  let received := traffic.flatMap Interactions.received
  let sent := traffic.flatMap Interactions.sent
  let some start := StockProgramSetup.initial? setup | return false
  let some records := w.records.mapM (SP1PublicValues.decode? .base) | return false
  let some finish := StockGlobalSum.scan start records | return false
  return !freshHintDestinations c.image inputs &&
    !checkInitializers c.image activity inputs && !checkRetirementHistory c.image activity inputs &&
    rows.length == 1 && w.chunks.length == 1 && origin == ⟨key,42,0⟩ &&
    pair.1 == ⟨key,1,0⟩ && !decide (received.Perm (setup ++ sent)) && finish != StockGlobalSum.offset

-- Relocate the first LUI from fresh scratch space to the ELF's data word.
-- This is never fresh. A first write of the loaded 42 still agrees with
-- program setup. Overwriting it with 1 breaks the Global sum.
private def checkLoadedHint (_ : Unit) : Bool :=
  let overlap := {claim with file := file 0x78000000 (words.set 0 0x78030537)}
  checkHintHandoffs claim 0 true && checkHintHandoffs claim 1 true &&
    checkHintHandoffs overlap 42 false && loadedHintMismatch {overlap with output := [1]}

/-- Check loader failures, the exact event bound and both physical witnesses. -/
def checks : List (String × (Unit → Bool)) :=
  [("loader", checkLoader), ("budget", checkBudget), ("branches", checkBranches), ("loaded-hint", checkLoadedHint)]

end SP1CleanTest.Core.BootElf
