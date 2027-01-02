module

meta import Clean.Air.WitnessGeneration
meta import Clean.Circuit.WitnessExport
meta import SP1Clean.Math.SP1Field
meta import SP1Clean.Proofs.Operations.WriteProbeLedger
meta import SP1Clean.Proofs.Operations.WriteQuietOpening
public import SP1Clean.Proofs.Operations.WriteProbeLedger
import SP1Clean.Proofs.Operations.WriteQuietOpening
public import SP1Clean.Math.SP1Field
public import Clean.Circuit.WitnessExport
public import Clean.Air.WitnessGeneration
import ToClean.Circuit.EmittedInteraction

/-! # Native WRITE read-only observer regressions

Evaluate generated witness cells and the actual flattened assertions. Compare both physical
messages with an independently fixed version supply and host request. The arithmetic row alone
cannot identify an upstream value; changing both value columns still fails the private ledger.
-/

public section

open Clean

namespace SP1CleanTest.Core.WriteProbe

open Circuit SP1Clean SP1Clean.WriteProbe

/-- info: exportable ✓ (514 witness cells) -/
#guard_msgs in
#assert_exportable (guarded (p := SP1Prime))

def version (key lower upper : ℕ) (value : Word SP1Field) : Version SP1Field :=
  Version.atKey (Address.ofNat key) (Address.ofNat lower) (Address.ofNat upper) value

def read (key clock : ℕ) (value : Word SP1Field) : Read SP1Field := ⟨Address.ofNat key, Address.ofNat clock, value⟩

/-- Check the actual AIR assertions and the two expected signed messages. -/
def evaluate (input : RowInput SP1Field) (supplied : Version SP1Field) (requested : Read SP1Field) (expectedMultiplicity : SP1Field := 1) :
    Bool × Bool :=
  let program := guarded.main (varFromOffset RowInput 0)
  let env := (program.proverEnvironment (.empty _) (.empty _) (toElements input).toList).toEnvironment
  let operations := (program.operations (size RowInput)).toFlat
  let assertions := operations.all fun op => match op with
    | .assert eq => env eq == 0
    | .lookup .. => false
    | _ => true
  let messages : List (String × Channel.Direction × SP1Field × Array SP1Field) := (FlatOperation.interactions operations).map fun abstract =>
    let actual := abstract.eval env
    (actual.channel.name, actual.direction, actual.mult, actual.msg)
  (assertions, messages == [((versionChannel (p := SP1Prime)).name, .pull, expectedMultiplicity, (toElements supplied).toArray),
    ((readChannel (p := SP1Prime)).name, .push, expectedMultiplicity, (toElements requested).toArray)])

def check (candidate : Version SP1Field) (time : ℕ) (supplied : Version SP1Field) (requested : Read SP1Field) : Bool × Bool :=
  evaluate (populate candidate requested.key (Address.ofNat time), 1) supplied requested

def held : Word SP1Field := #v[7, 11, 23, 65535]
def forged : Word SP1Field := #v[7, 11, 24, 65535]

/-- Genesis includes zero. Both interior endpoints and the final 48-bit clock are accepted. -/
theorem acceptsLegalProbes :
    [(12, 0, 15, 0), (65536, 17, 32, 17), (65536, 17, 32, 32),
     (2 ^ 48 - 8, 2 ^ 24, 2 ^ 48 - 1, 2 ^ 48 - 1)].all (fun (key, lo, hi, clock) =>
      let v := version key lo hi held
      check v clock v (read key clock held) == (true, true)) = true := by native_decide

/-- The guarded AIR accepts all three aligned keys on one genuine range and excludes its
neighbors, an unaligned interior address and an x12 read with the same returned word. -/
example :
    let v : Version SP1Field := ⟨Address.ofNat 65536, Address.ofNat 65552, Address.ofNat 0, Address.ofNat 64, held⟩
    ([65536,65544,65552,65560,65537,12].map fun key => (check v 32 v (read key 32 held)).1) =
      [true,true,true,false,false,false] := by native_decide

/-- A later genuine interval, a reversed interval, misaligned RAM, another register, and
noncanonical clock/value limbs fail even when the advertised supply matches the row. -/
theorem rejectsMalformedRows :
    let ram := version 65536 17 32 held
    let badWord := version 65536 17 32 #v[7, 11, 23, 65536]
    let badClock : fields 3 SP1Field := #v[65553, 0, 0]
    [!(check ram 16 ram (read 65536 16 held)).1,
     !(check (version 65536 33 17 held) 24 ram (read 65536 24 held)).1,
     !(check (version 65537 17 32 held) 24 ram (read 65537 24 held)).1,
     !(check (version 11 17 32 held) 24 ram (read 11 24 held)).1,
     !(evaluate ({ populate ram ram.firstKey (Address.ofNat 24) with quotients := #v[1, 0, 0] }, 1) ram (read 65536 24 held)).1,
     !(check badWord 24 badWord (read 65536 24 badWord.value)).1,
     !(evaluate (populate ram ram.firstKey badClock, 1) ram ⟨ram.firstKey, badClock, held⟩).1,
     !(evaluate (populate ram ram.firstKey (Address.ofNat 24), 2) ram (read 65536 24 held)).1].all id = true := by
  native_decide

/-- A disabled row retains the two correctly shaped occurrences with zero weight, even when
its unconstrained payload would fail an active address and clock check. -/
theorem paddingEmitsZeroWeight :
    let unused := version 11 33 17 forged
    evaluate (populate unused (Address.ofNat 11) (Address.ofNat 42), 0) unused (read 11 42 forged) 0 = (true, true) := by
  native_decide

/-- A well-formed alternate value or shifted clock is caught by the full private receipts.
Replacing the claimed version endpoints also changes the required version message. -/
theorem rejectsForgedJoins :
    let correct := version 65536 17 32 held
    let other := version 65536 17 32 forged
    [check other 23 correct (read 65536 23 forged),
     check correct 24 correct (read 65536 23 held),
     check (version 65536 16 32 held) 23 correct (read 65536 23 held)] =
      [(true, false), (true, false), (true, false)] := by native_decide

private def word (n : ℕ) : Word SP1Field := Word.ofBitVec64 (BitVec.ofNat 64 n)

private def quietRow (previous current sourceLo sourceHi first last : ℕ) : QuietRange.Inputs SP1Field :=
  ⟨word previous, word current, ⟨word sourceLo,word sourceHi,held⟩,Address.ofNat first,Address.ofNat last⟩

/-- Run the actual arithmetic and compare the three private occurrences against the two
independent source payloads and the repeated probe version. -/
private def quietCheck (r : QuietRange.Inputs SP1Field) (count : SP1Field) : Bool × Bool :=
  let memory : Semantics.ByteMemory := ⟨[]⟩
  let program := QuietOpening.main memory (varFromOffset QuietOpening.Inputs 0)
  let env := (program.proverEnvironment (.empty _) (.empty _) (toElements (M := QuietOpening.Inputs) (r,count)).toList).toEnvironment
  let flat := (program.operations (size QuietOpening.Inputs)).toFlat
  let valid := flat.all fun op => match op with
    | .assert eq => env eq == 0
    | .lookup .. => false
    | _ => true
  let actual := (FlatOperation.interactions flat).map fun a => a.eval env
  let wanted := [(QuietOpening.source memory).channel.pulledValue ⟨r.source,1⟩,
    OrderedMemoryGap.channel.pulledValue (r.previous,r.current),versionChannel.pushedIfValue count r.version]
  let payload (a : Interaction SP1Field) := (a.channel.name,a.direction,a.mult,a.msg)
  (valid,actual.map payload == wanted.map payload)

/-- Both original records at the ends of a gap are excluded. The fixed upper bound is
exclusive, x12 cannot enter a quiet span, and the high sentinel survives limb carries. -/
example :
    let top := 2^48
    let rs := [quietRow 65529 65561 65536 65560 65536 65552,
      quietRow 65537 65561 65536 65560 65536 65552,
      quietRow 65529 65553 65536 65560 65536 65552,
      quietRow 65529 65561 65536 65552 65536 65552,
      quietRow 0 65561 0 65560 12 65552,
      quietRow 65529 65561 65536 65560 65552 65536,
      quietRow 65529 (top+1) 65536 top (top-8) (top-8),
      quietRow 65529 (top+1) 65536 top (top-1) (top-1),
      quietRow 65529 top 65536 top (top-1) (top-1)]
    rs.map (fun r => quietCheck r 3) =
      [(true,true),(false,true),(false,true),(false,true),(false,true),(false,true),(true,true),(true,true),(false,true)] := by native_decide

open Air.Flat.WitnessGeneration in
private def countQuiet : Except String (ℕ × SP1Field × SP1Field × SP1Field × Bool) := do
  let r := quietRow 65529 65561 65536 65560 65536 65552
  let c := QuietOpening.component (p := SP1Prime) ⟨[]⟩
  let key := [UInt64.ofNat (Address.toNat r.firstKey), UInt64.ofNat (Address.toNat r.lastKey)]
  let idx ← Witgen.HintIndex.prepareKeys (Input := ProvablePair QuietRange.Inputs field) [(key,(r,1))]
  let name := c.circuit.name
  let hints : ProverHint SP1Field := readNamedRows [
    (name ++ ".index", .ofRows (idx.index.map (·.toArray)) 1),
    (name, .ofRows (idx.inputs.map (·.toArray)) (size (ProvablePair QuietRange.Inputs field)))]
  let column ← (validateComponent c).mapError toString
  let state := ComponentState.initial c column
  let query (v : Version SP1Field) (mult : ℤ) : Demand SP1Field := ⟨(versionChannel (p := SP1Prime)).name, (toElements v).toArray, mult⟩
  let some added := state.answer? (query r.version (-1)) (.empty SP1Field) hints | throw "missing quiet version"
  let state := state.applyChange added
  let some repeated := state.answer? (query r.version (-2)) (.empty SP1Field) hints | throw "missing repeated quiet version"
  let state := state.applyChange repeated
  let some row := state.rows[0]? | throw "missing counted opening"
  let [fixed,gap,version] := rowInteractions state row (.empty SP1Field) | throw "wrong quiet opening traffic"
  return (state.rows.size,fixed.mult,gap.mult,version.mult,
    (state.answer? (query { r.version with value := forged } (-1)) (.empty SP1Field) hints).isNone)

/-- Real demand routing coalesces repeated pulls into one counted version. Both original
source requests stay at unit weight and a forged value at the same endpoints is rejected. -/
example : countQuiet = .ok (1,1,1,3,true) := by native_decide

/-- Run the registered demand guard with actual private index pages and canonical row inputs. -/
def routing (request : Read SP1Field) : Except String Bool := do
  let clock : UInt64 := 2 ^ 32 + 17
  let ram : UInt64 := 2 ^ 40 + 8
  let input (key time : UInt64) (value : Word SP1Field) : RowInput SP1Field :=
    (populate (version key.toNat 0 (2 ^ 48 - 1) value) (Address.ofNat key.toNat) (Address.ofNat time.toNat), 1)
  let indexed ← Witgen.HintIndex.prepareKeys (Input := RowInput)
    [([clock, 12], input 12 clock held), ([clock, ram], input ram clock forged),
     ([clock + 1, ram], input ram (clock + 1) held)]
  let name := (guarded (p := SP1Prime)).name
  let hints : ProverHint SP1Field := Air.Flat.WitnessGeneration.readNamedRows [
    (name ++ ".index", .ofRows (indexed.index.map (·.toArray)) 1),
    (name, .ofRows (indexed.inputs.map (·.toArray)) (size RowInput))]
  match generation (p := SP1Prime) with
  | .demand mode => pure (mode.accepts
      ⟨(readChannel (p := SP1Prime)).name, (toElements request).toArray, -1⟩ (.empty SP1Field) hints)
  | .preallocated _ => throw "expected one row per probe request"

/-- Actual Clean routing distinguishes both high-limb keys, both high-limb clocks, and a
forged payload with the correct key and clock. The absent row cannot answer a zero-word demand. -/
theorem routesFullReceipt :
    let clock := 2 ^ 32 + 17
    let ram := 2 ^ 40 + 8
    ([read 12 clock held, read ram clock forged, read ram (clock + 1) held, read ram clock held,
      read 12 (clock + 1) 0, read (ram + 8) clock 0].mapM routing) =
      .ok [true, true, true, false, false, false] := by native_decide

end SP1CleanTest.Core.WriteProbe
