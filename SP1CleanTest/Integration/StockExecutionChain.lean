module

public import SP1Clean.Export.ShardExecutionChain
public import SP1CleanTest.Integration.StockCommitmentChain

/-! # Opening released Core records with a native boot-to-HALT guest -/

public section

open Clean

namespace SP1CleanTest.Integration.StockExecutionChain
open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.Export
open SP1CleanTest.Integration.StockCommitmentChain (fixture banks)
open SP1Clean.Export.NativeShard.SpatialReads

/-- The common Rust commitment guest with an optional instruction prefix at its entry. -/
@[expose] def guestImage (prefixCode : List (BitVec 32)) : ProgramImage :=
  let addi (rd rs imm : Nat) := BitVec.ofNat 32 (imm * 2^20 + rs * 2^15 + rd * 2^7 + 0x13)
  let shift := (0x00859593 : BitVec 32) -- SLLI x11, x11, 8
  let code := [addi 5 0 16, addi 10 0 3, addi 11 0 0x12, shift, addi 11 11 0x34, shift,
    addi 11 11 0xab, shift, addi 11 11 0xcd, 0x73,
    addi 5 0 26, addi 10 0 7, addi 11 0 0x65, shift, addi 11 11 0x43, shift, addi 11 11 0x21, 0x73,
    addi 5 0 0, addi 10 0 0, addi 11 0 0, 0x73]
  { entry := 0x78000000, image := [],
    rom := (prefixCode ++ code).zipIdx.map fun (word, i) => (0x78000000 + BitVec.ofNat 64 (4 * i), word) }

/-- Replay the Rust labels on the guest ROM, compile and verify all three native witnesses,
and check the original Rust fields against their endpoints. A consistent change to the final
clock or cumulative exit code still fails to open the native execution. -/
@[expose] def checkGuest (_ : Unit) : Bool := Id.run do
  let image := guestImage []
  let .ok (events, raw) := fixture | return false
  let [first, active, last] := raw | return false
  let source : ExecutionSnapshot := { sail := { registers := (Semantics.configuredState image.entry).regs,
                                                memory := image.initialMemory }, host := {}, clock := 1 }
  let some target := source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program events | return false
  let ctx : InstalledAssembly.Context := ⟨image, source, target, banks, InstalledAssembly.fixedProviderPreset⟩
  let some pieces := Payload.partition? ctx events [0,events.length] | return false
  let mut shards : Array InstalledAssembly.LocalStatement := #[]
  for (part, es) in pieces do
    let some witness := TraceGen.SparseTape.compileBoundary? part es | return false
    unless Payload.checkExecution part witness es do return false
    shards := shards.push ⟨part, witness.publicInput, witness.heights⟩
  let wrongClock := [first, active.set! 120 953, (last.set! 116 953).set! 120 953]
  let wrongExit := [first, active.set! 87 9, (last.set! 86 9).set! 87 9]
  return [SP1PublicValuesLayout.base, .mprotect].all fun layout =>
    let check := Payload.checkCoreOpenings layout #v[0,30720,0] true banks shards.toList (pieces.map Prod.snd)
    check raw && !check wrongClock && !check wrongExit

end SP1CleanTest.Integration.StockExecutionChain
