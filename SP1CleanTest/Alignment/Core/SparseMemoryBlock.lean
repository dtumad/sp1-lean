module

meta import SP1CleanTest.Core.SparseTape
meta import SP1Clean.Export.SparseMemoryBlock
import SP1Clean.Export.SparseMemoryBlock
public import SP1CleanTest.Core.SparseTape

/-! # The original RAM publishers and finalizers on a mixed sparse tape -/

public section

open Clean hiding Table

namespace SP1CleanTest.Alignment.Core.SparseMemoryBlock
open SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Soundness SP1CleanTest.Core.SparseTape
open Circuit Air.Flat

private def inputs (t : Table SP1Field) := t.table.map fun cells =>
  valueFromOffset HintReadWordChip.RowInput 0 (Environment.fromArray cells t.data)

private def ramEnds (t : Table SP1Field) := t.table.filterMap fun cells =>
  let row := valueFromOffset (OrderedMemoryProvider.RowInput Channels.MemoryMsg) 0 (Environment.fromArray cells t.data)
  if row.2 = 1 then
    let r := row.1.payload
    some (r.addr0.val + 2^16 * r.addr1.val + 2^32 * r.addr2.val, Word.toNat r.value)
  else none

def checked : Bool := (SparseTape.retirements? image source tape).any fun (groups,out) =>
  (SparseTape.memorySources? source groups [80000] (.empty _) (.empty _)).any fun src =>
    let transfer := inputs (src (.host (.word false)))
    let padding := inputs (src (.host (.word true)))
    let live := 0x0807060504030201
    let endWords := ramEnds (src (.finalizer true))
    groups.length == tape.length && observed out.1.state &&
      transfer.map (fun r => (Address.toNat r.1.address, Word.toNat r.1.ram.prior.value, Word.toNat r.1.ram.new_value)) ==
        [(70000,0,live)] &&
      padding.map (fun r => (Address.toNat r.1.address, Word.toNat r.1.ram.new_value)) == [(70008,0)] &&
      endWords == [(70000,live),(70008,live),(80000,42)]

/-- The extra zero padding word is published by the last-word table, then overwritten
by SD. The ordered finalizer also includes an explicitly opened but untouched source key. -/
theorem mixed_sparse_tape : checked = true := by native_decide

end SP1CleanTest.Alignment.Core.SparseMemoryBlock
