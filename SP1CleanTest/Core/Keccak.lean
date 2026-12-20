module

meta import SP1Clean.Proofs.Completeness.KeccakRows
public import SP1Clean.Semantics.Execution.KeccakReplay
import SP1Clean.Proofs.Completeness.KeccakRows
import SP1Clean.FormalModel.Shard
public import SP1Clean.Math.SP1Field

/-! # Released supervisor Keccak calling convention and known-answer tests

Expected lanes follow XKCP's KeccakF-1600-IntermediateValues.txt, first and second permutations.
The second call consumes the guest bytes written by the first.
-/

public section

namespace SP1CleanTest.Core.Keccak
open SP1Clean SP1Clean.Semantics SP1Clean.Machine LeanRV64D

private def once : Vector (BitVec 64) 25 := #v[
  0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D, 0x8B284E056253D057,
  0xFF97A42D7F8E6FD4, 0x90FEE5A0A44647C4, 0x8C5BDA0CD6192E76, 0xAD30A6F71B19059C, 0x30935AB7D08FFC64,
  0xEB5AA93F2317D635, 0xA9A6E6260D712103, 0x81A57C16DBCF555F, 0x43B831CD0347C826, 0x01F22F1A11A5569F,
  0x05E5635A21D9AE61, 0x64BEFEF28CC970F2, 0x613670957BC46611, 0xB87C5A554FD00ECB, 0x8C3EE88A1CCF32C8,
  0x940C7922AE3A2614, 0x1841F924A2C509E4, 0x16F53526E70465C2, 0x75F644E97F30A13B, 0xEAF1FF7B5CECA249]
private def twice : Vector (BitVec 64) 25 := #v[
  0x2D5C954DF96ECB3C, 0x6A332CD07057B56D, 0x093D8D1270D76B6C, 0x8A20D9B25569D094, 0x4F9C4F99E5E7F156,
  0xF957B9A2DA65FB38, 0x85773DAE1275AF0D, 0xFAF4F247C3D810F7, 0x1F1B9EE6F79A8759, 0xE4FECC0FEE98B425,
  0x68CE61B6B9CE68A1, 0xDEEA66C4BA8F974F, 0x33C43D836EAFB1F5, 0xE00654042719DBD9, 0x7CF8A9F009831265,
  0xFD5449A6BF174743, 0x97DDAD33D8994B40, 0x48EAD5FC5D0BE774, 0xE3B8C8EE55B7B03C, 0x91A0226E649E42E9,
  0x900E3129E7BADD7B, 0x202A9EC5FAA3CCE8, 0x5B3402464E1C3DB6, 0x609F4E62A44C1059, 0x20D06CD26A8FBF5C]

private def image : ProgramImage where
  entry := 65536
  rom := [(65536, 0x73), (65540, 0x73), (65544, 0x00053103)]
  image := []

private def policy := FormalModel.Shard.policy SP1Prime image
private def ptr : BitVec 64 := 70000

private def source : ExecutionSnapshot where
  sail := {
    registers := (((configuredState 65536).regs.insert Register.x5 Keccak.code).insert
                 Register.x10 ptr).insert Register.x11 0
    memory := image.initialMemory }
  host := { stdout := [42] }
  clock := 1001

private def matchesLanes (s : ExecutionSnapshot) (expected : Vector (BitVec 64) 25) : Bool :=
  (List.finRange 25).all fun i => s.sail.memory.readWord (ptr.toNat + 8 * i.val) == expected[i]

private def first := Machine.ExecutionEvent.syscall (Keccak.event 1001 65536 ptr)
private def second := Machine.ExecutionEvent.syscall (Keccak.event 1265 65540 ptr)

/-- Semantic output words in guest order for the independent Rust executor comparison. -/
def guestWords : Except String (List (List ℕ)) := do
  let mut state := source
  let mut outputs := []
  for label in [first, second] do
    let some next := state.replaySupervisor? policy image.program [label]
      | throw "Keccak fixture did not retire"
    outputs := outputs ++ [(List.range 25).map fun i => (next.sail.memory.readWord (ptr.toNat + 8 * i)).toNat]
    state := next
  return outputs

example : ((source.replaySupervisor? policy image.program [first]).any
    (fun s => matchesLanes s once && s.clock == 1265)) = true := by native_decide

example : ((source.replaySupervisor? policy image.program [first, second, .ordinary]).any
    (fun s => matchesLanes s twice && s.sail.skeleton.get_reg? 2 == some twice[0] &&
      s.host == source.host && s.clock == 1537)) = true := by native_decide

example : (source.replayNative? policy image.program [first]).isNone := by native_decide
example : (source.replaySupervisor? policy image.program [second]).isNone := by native_decide

private def chronologicalAccesses : Bool := Id.run do
  let some tape := TraceGen.SparseTape.Supervisor.compile? policy image.program source (fun _ => 0)
      [first, second, .ordinary] | return false
  let [.keccak _ _ _, .keccak _ controller _, .core (.ordinary _)] := tape.rows | return false
  return (List.finRange 25).all (fun i =>
      controller.reads[i].access_timestamp.prev_low.val == 1002 &&
      controller.writes[i].access_timestamp.prev_low.val == 1265) &&
    tape.frontier (.ram (TraceGen.SparseTape.Supervisor.laneCell ptr.toNat 0)) == 1530 &&
    tape.frontier (.ram (TraceGen.SparseTape.Supervisor.laneCell ptr.toNat 1)) == 1266 &&
    tape.frontier (.ram (BitVec.ofNat 61 (ptr.toNat / 8 + 25))) == 0 &&
    matchesLanes tape.final twice

example : chronologicalAccesses = true := by native_decide

example : Keccak.allowed policy.memory (2 ^ 48 - 208) = true := by native_decide
example : Keccak.allowed policy.memory (2 ^ 48 - 200) = false := by native_decide
example : Keccak.allowed policy.memory 70001 = false := by native_decide
example : Keccak.allowed policy.memory 65536 = false := by native_decide
example : Keccak.allowed policy.memory 65528 = false := by native_decide

-- Both endpoints are writable. The instruction bytes in the middle still exclude the buffer.
private def interior : ProgramImage := { image with rom := [(70096, 0x73)], entry := 70096 }
example : (interior.readOnly 70000, interior.readOnly 70199,
    Keccak.allowed (FormalModel.Shard.policy SP1Prime interior).memory 70000) = (false, false, false) := by native_decide

end SP1CleanTest.Core.Keccak
