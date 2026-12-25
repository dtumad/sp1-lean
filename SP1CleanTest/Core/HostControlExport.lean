module

public import SP1CleanTest.Core.ComponentExport
public import SP1Clean.Proofs.Chips.WritePacket.Ledger
public import SP1Clean.Proofs.Operations.WriteEffects
public import SP1Clean.Proofs.Operations.WriteQuietOpening
public import SP1Clean.Semantics.ReleasePolicy
public import SP1Clean.Proofs.Chips.HostCommitChip.Populate
public import SP1Clean.Proofs.Chips.HostHaltChip.Formal
public import SP1Clean.Proofs.Chips.HostNoopChip.Choice
public import SP1Clean.Proofs.Chips.HostHintLengthChip.Populate
public import SP1Clean.Proofs.Chips.HostHintReadChip.Populate
public import SP1Clean.Proofs.Chips.HostHintReadChip.Guarded
public import SP1Clean.Proofs.Chips.HostHintLengthChip.Guarded
public import SP1Clean.Native.Operations.HostCommitBoundary
import ToClean.Air.TableBuild

/-! # Built-in exports of native control, commitment and hint handlers

The installed production components and the separate VERIFY receiver retain their complete declared channels. Rust
compares active effects against released execution and retains the separate per-call receipt
and shard-public contracts. Commitment rows have Boolean activity for padding; terminals
and the other control handlers remain actual events.
-/

public section

open Clean

namespace SP1CleanTest.Core.HostControlExport

open Circuit Air.Flat SP1Clean ComponentExport

private def commitName (deferred : Bool) (slot : Fin 8) : String :=
  s!"host_{if deferred then "deferred" else "commit"}_{slot.val}"

/-- Immutable program words for the released WRITE comparison. Adjacent equal words at
the end form one fixed-source interval. -/
private def writeMemory : Semantics.ByteMemory :=
  ([0x0123456789abcdef,0xfedcba9876543210,0x1020304050607080,0x1020304050607080] : List (BitVec 64)).zipIdx.foldl
    (fun memory (value,index) =>
      memory.writeBytes (262144 + 8 * index) ((List.range 8).map fun lane => value.extractLsb' (8 * lane) 8)) {}

/-- Installed host components, the native read-only WRITE opening, and the VERIFY receiver. -/
def rustExports : List (String × Except String String) :=
  [("write_packet.rs", exportRust WritePacket.component.circuit),
   ("write_route.rs", exportRust WriteEffects.requestComponent.circuit),
   ("write_octets.rs", exportRust WriteEffects.wordComponent.circuit),
   ("write_quiet_opening.rs", exportRust (WriteProbe.QuietOpening.component writeMemory).circuit),
   ("host_halt.rs", exportRust HostHaltChip.circuit),
   ("host_enter.rs", exportRust (HostNoopChip.circuit .enter)),
   ("host_verify.rs", exportRust (HostNoopChip.circuit .verify)),
   ("host_enter_or_verify.rs", exportRust HostNoopChip.choiceCircuit)] ++
  [false, true].flatMap (fun deferred =>
    (List.finRange 8).map fun slot =>
      (s!"{commitName deferred slot}.rs", exportRust (HostCommitChip.circuit deferred slot))) ++
  [("host_commit_terminal.rs", exportRust (HostCommitBoundary.terminal false)),
   ("host_deferred_terminal.rs", exportRust (HostCommitBoundary.terminal true)),
   ("host_hint_length_empty.rs", exportRust (HostHintLengthChip.guardedCircuit true)),
   ("host_hint_length.rs", exportRust (HostHintLengthChip.guardedCircuit false)),
   ("host_hint_read.rs", exportRust HostHintReadChip.guardedCircuit)]

private def word (value : ℕ) : Word SP1Field := Word.ofBitVec64 (BitVec.ofNat 64 value)

private def call (code arg1 arg2 result : ℕ) : HostCallChip.Message SP1Field :=
  ⟨0, 265, word code, word arg1, word arg2, word result⟩

private def previous : HostCommitChip.State SP1Field :=
  ⟨0, 1, Vector.ofFn fun i : Fin 8 => word (100 + i.val)⟩

private def rowReference {Input : TypeMap} [ProvableType Input]
    (name : String) (circuit : GeneralFormalCircuit SP1Field Input unit) (input : Input SP1Field) : Lean.Json :=
  let component := ComponentExport.component circuit
  let data : ProverData SP1Field := .empty SP1Field
  let row := component.buildRow input data (ProverHint.empty SP1Field)
  let interactions := component.rowOperations.interactionValues (Environment.fromArray row data)
  Lean.Json.mkObj [("name", Lean.toJson name),
    ("input", Lean.toJson ((toElements input).toArray.map (·.val))),
    ("row", Lean.toJson (row.map (·.val))),
    ("ledger", Lean.toJson (interactions.map fun interaction =>
      Lean.Json.arr #[Lean.toJson interaction.channel.name, Lean.toJson interaction.signedMult.val,
        Lean.toJson (interaction.msg.toList.map (·.val))]))]

/-- Lean constructor references authenticate the Rust field adapter and every physical occurrence. -/
def reference : Lean.Json := Lean.Json.mkObj [("rows", Lean.toJson (
  [rowReference "host_halt" HostHaltChip.circuit
      (HostHaltChip.populate (call 0 (SP1Prime - 1) (2 ^ 64 - 1) 0)),
   rowReference "host_enter" (HostNoopChip.circuit .enter) (call 3 (2 ^ 64 - 1) 0 0)] ++
  [false, true].flatMap (fun deferred => (List.finRange 8).map fun slot =>
    let code := if deferred then 26 else 16
    rowReference (commitName deferred slot) (HostCommitChip.circuit deferred slot)
      (HostCommitChip.populate deferred (call code slot.val 131075 code) previous, 1)) ++
  [rowReference "host_commit_terminal" (HostCommitBoundary.terminal false) previous,
   rowReference "host_deferred_terminal" (HostCommitBoundary.terminal true) previous])),
  ("verify", rowReference "host_verify" (HostNoopChip.circuit .verify) (call 27 (2 ^ 64 - 1) 1 27)),
  ("releaseExitPolicy", Lean.toJson ([0, 1, 2, 3, 65536, SP1Prime - 1, 2 ^ 32 - 1].map
    fun code : ℕ => Lean.Json.mkObj [("code", Lean.toJson code),
      ("accepted", Lean.toJson (Semantics.ReleasePolicy.acceptsExit (BitVec.ofNat 32 code)))]))]

private def hintExecution (hints : List Semantics.Bytes) (kind : Semantics.SyscallKind)
    (arg1 arg2 : ℕ) : Except String Semantics.HostExecution :=
  let host : Semantics.HostState := { io := { hints } }
  let context : Semantics.HostReadContext := {
    register := fun index =>
      if index = 5 then some kind.code
      else if index = 10 then some (BitVec.ofNat 64 arg1)
      else if index = 11 then some (BitVec.ofNat 64 arg2)
      else none
    byte := fun _ => none }
  match host.run ⟨{ readOnly := fun _ => false }, SP1Prime⟩ context with
  | some executed => .ok executed
  | none => .error "native hint reference execution failed"

/-- Constructor rows from native execution include empty queues, empty hints and limb carries. -/
def hintReference : Except String Lean.Json := do
  let empty ← hintExecution [] .hintLength (2 ^ 64 - 1) 17
  let initial := rowReference "host_hint_length_empty" (HostHintLengthChip.guardedCircuit true)
    (HostHintLengthChip.populate #[] 0 1 265 empty,1)
  let cases ← [0, 1, 7, 8, 9, 16, 17, 65535, 65536].mapM fun length => do
    let bytes : Semantics.Bytes := (List.range length).map fun index => BitVec.ofNat 8 (19 * index + 3)
    let hints := [bytes, [BitVec.ofNat 8 99]]
    let store := Semantics.HintQueue.ofList hints
    let address := if length % 2 = 0 then 131072 else 131064
    let observe ← hintExecution hints .hintLength (2 ^ 64 - 1) 17
    let read ← hintExecution hints .hintRead address length
    pure [rowReference "host_hint_length" (HostHintLengthChip.guardedCircuit false)
        (HostHintLengthChip.populate store.1 store.2 1 265 observe,1),
      rowReference "host_hint_read" HostHintReadChip.guardedCircuit
        (HostHintReadChip.populate store.1 store.2 1 265 read,1)]
  return Lean.toJson (initial :: cases.flatten)

end SP1CleanTest.Core.HostControlExport
