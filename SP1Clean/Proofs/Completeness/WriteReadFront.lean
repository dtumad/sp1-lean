module

public import SP1Clean.Soundness.WriteSourceRows
public import SP1Clean.Proofs.Completeness.WriteCountedRouting
public import SP1Clean.Proofs.Completeness.WritePacketAssembly
public import SP1Clean.Math.SP1Field

/-! # Executable five-table native observer front

The 31 original source tables expose their registered Memory readback sites on their real
physical rows. The WRITE headers and buffer reads select these occurrences and fund exactly
the publisher rows that answer them. The five tables use their own actual guarded heights.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteProbe.Counted
open Circuit Air.Flat Semantics Machine TraceGen AccessInventory

/-- Emit the readback supplier, probes, guest headers, buffer spans and aligned words in verifier order. -/
@[expose] def readFront? (original : Source → Table SP1Field) (batch : List (WriteBuffer.PacketRows SP1Field)) (data : ProverData SP1Field) :
    Option (List (Table SP1Field)) :=
  let physical := live (records original)
  match route? physical ((WriteBuffer.readDemand batch).map Prod.snd) with
  | none => none
  | some requests =>
    let supply := allocated physical requests
    let checks := probes physical requests
    let headers := batch.map fun r => WritePacket.fromHeader r.span.header
    let spans := batch.map WriteBuffer.PacketRows.span
    let words := batch.flatMap WriteBuffer.PacketRows.steps
    if fit : WitnessGeneration.demandHeight supply.length ≤ UInt64.size ∧ WitnessGeneration.demandHeight checks.length ≤ UInt64.size ∧
        WitnessGeneration.demandHeight headers.length ≤ UInt64.size ∧ WitnessGeneration.demandHeight spans.length ≤ UInt64.size ∧
        WitnessGeneration.demandHeight words.length ≤ UInt64.size then
      some [table supply data fit.1,WriteProbe.table checks data fit.2.1,WritePacket.table headers data fit.2.2.1,
        WriteBuffer.spanTable spans data fit.2.2.2.1,WriteBuffer.wordTable words data fit.2.2.2.2]
    else none

/-- At the original certified routing and physical heights this front is exactly the five previously installed tables. -/
theorem readFront?_of_route (original : Source → Table SP1Field) (batch : List (WriteBuffer.PacketRows SP1Field)) (data : ProverData SP1Field)
    {requests} (routed : route? (live (records original)) ((WriteBuffer.readDemand batch).map Prod.snd) = some requests)
    (hc hq hp hs hw) : readFront? original batch data = some
      [table (allocated (live (records original)) requests) data hc,WriteProbe.table (probes (live (records original)) requests) data hq,
      WritePacket.table (batch.map fun r => WritePacket.fromHeader r.span.header) data hp,
      WriteBuffer.spanTable (batch.map WriteBuffer.PacketRows.span) data hs,
      WriteBuffer.wordTable (batch.flatMap WriteBuffer.PacketRows.steps) data hw] := by
  dsimp only [readFront?]
  rw [routed]
  exact dite_eq_left ⟨hc,hq,hp,hs,hw⟩

end SP1Clean.WriteProbe.Counted
