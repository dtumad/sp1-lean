module

public import SP1Clean.Proofs.Operations.WriteCellEndpoint
public import SP1Clean.Proofs.Operations.AddOperation.Formal
public import SP1Clean.Native.Operations.WordRangeCheck
public import SP1Clean.Native.Operations.AddressOrder
public import SP1Clean.Native.Operations.AddressSuccessor

/-! # Native WRITE buffer span and aligned-word cursor

Each header produces one start and consumes one exclusive stop. A word row consumes a
cursor, reads one aligned guest word at the same clock, and produces its exact successor.
-/

public section

open Clean

namespace SP1Clean.WriteBuffer

open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The original address with its floor-division witness. -/
@[expose] def Span.startEndpoint {F : Type} (s : Span F) : Endpoint F := ⟨s.header.address, s.startQuotients, s.first⟩
/-- The exclusive full byte endpoint with its ceiling-division witness. -/
@[expose] def Span.endEndpoint {F : Type} (s : Span F) : Endpoint F := ⟨s.finish, s.endQuotients, s.stop⟩

/-- First possible guest RAM cell expressed as a word index. -/
@[expose] def minimum : fields 3 (ZMod p) := Address.ofNat (2 ^ 13)

/-- Fixed length bit, checked independently of the four-limb adder, excludes 64-bit wrap. -/
@[expose] def spanMain (s : Var Span (ZMod p)) : Circuit (ZMod p) Unit := do
  let _ ← Endpoint.circuit false s.startEndpoint
  let _ ← Endpoint.circuit true s.endEndpoint
  assertion WordRangeCheck.circuit s.header.length
  assertBool s.header.length[3]
  assertion AddOperation.circuit ⟨s.header.address, s.header.length, ⟨s.finish⟩, 1⟩
  assertion AddressOrder.circuit ⟨const minimum, s.first⟩
  WritePacket.channel.pull s.header
  channel.push s.source
  channel.pull s.target
  effectHeaderChannel.push s.header

instance spanElaborated : ElaboratedCircuit (ZMod p) Span unit spanMain := by elaborate_circuit

/-- All words are observed through the native read-only probe. -/
@[expose] def Step.division {F : Type} [Zero F] (s : Step F) : AddressDiv8.Inputs F :=
  ⟨Address.asWord s.read.key, s.quotients⟩

/-- The cursor index and the RAM key are bound by division of the actual read receipt. -/
@[expose] def stepMain (s : Var Step (ZMod p)) : Circuit (ZMod p) Unit := do
  let div ← AddressDiv8.circuit s.division
  div.quotient === s.index
  assertZero div.remainder
  let next ← AddressSuccessor.circuit div.quotient
  next === s.next
  channel.pull s.source
  WriteProbe.readChannel.pull s.read
  channel.push s.target
  wordChannel.push s.read

instance stepElaborated : ElaboratedCircuit (ZMod p) Step unit stepMain := by elaborate_circuit

end SP1Clean.WriteBuffer
