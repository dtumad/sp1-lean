/-
Authors: Devon Tuma
-/
module

public import SP1CleanTest.Alignment.Core.BootPublic
public import BootTables.Practical
import BootTables.Language
import SP1Clean.Export.BootSlotCapacity

/-! # One public installation, two tapes and both verifier paths

The examples driver calls this test explicitly. Importing the module checks its
types without compiling or proving the guest twice on every change. The fixed
coins make the replay reproducible. The soundness theorem samples fresh coins.
-/

public section

open Clean

namespace SP1CleanTest.Core.BootElf.Protocol
open SP1Clean SP1Clean.Semantics SP1Clean.FormalModel SP1Clean.Export
open SP1Clean.Export.BootExecution SP1Clean.Export.BootTables
open CleanArkLib.LogUp
open scoped SP1Clean.Export.BootTables.Committed

-- The preset-wide layout covers all bounded executions in the deterministic
-- relation. Its snapshot alone exceeds the scan bound of the practical verifier.
example (elf : ElfBootClaim) (s : Practical.Setup releaseLayout elf) : False := by
  have h := (Channels.degree_le s.claim (releaseLayout s.claim) (.inr .snapshot)).trans s.full
  change (releaseLayout s.claim).advice.queue + (releaseSlotBudget s.claim)[108] - 1 ≤ 25_003 at h
  rw [releaseSlotBudget_snapshot] at h
  omega

abbrev Setup := Practical.Setup policy claim

/-- No randomness is taken from the prover in the security theorem. -/
private def coin (seed i : Nat) : SP1Field :=
  (seed + 11 : SP1Field) ^ (i + 1) + i + 3

private def scan (s : Setup) (r : Nat) : s.Coins r :=
  fun a b => coin (a.val + 7) b.val

private def tape (s : Setup) (i : Fin 9) : s.byte.Tape where
  tuple j := if i.val = 0 then 0 else coin (i.val + 101) j.val
  batch j := coin (i.val + 211) j.val
  coins j := coin (i.val + 307) j.val

private def record (start : Nat) (message : String) : IO Nat := do
  let now ← IO.monoMsNow
  IO.println s!"{message} in {now - start} ms"
  return now

private def mutations (s : Setup) (w : s.Assignment) : IO Unit := do
  let broken := {w with advice := {w.advice with
    source := (w.advice.source.1, w.advice.source.2.setIfInBounds 0 1)}}
  if GuardRead.check broken then throw (IO.userError "accepted a malformed start marker")
  -- The faster reader assumes the initial marker when the second slot contains a byte.
  -- The raw decoder discards all data before the first marker.
  unless s.suffix broken == [] && CleanArkLib.Extraction.checked broken.advice.source == [[0]] do
    throw (IO.userError "expected the two readers to disagree on a missing initial marker")
  let some ram := unusedValue? s.claim w.cells true | throw (IO.userError "no unused RAM row")
  let changed := {w with cells := ram}
  if (Auxiliary.prepare changed).check then throw (IO.userError "accepted an altered zero-demand RAM value")
  if (CleanArkLib.CommittedCheck.disclose s.Assignment).verify () changed w () then
    throw (IO.userError "opened a disclosure with a different assignment")

open PFunctor Gadgets.ByteChunks in
-- The replay below checks each computational premise. This application
-- also checks that the lower bound covers every address in the opening.
example (s : Setup) {r : Reader.Program SP1Prime (policy s.claim).advice.queue}
    (found : FieldReads.oneByte? s.claim _ = some r)
    {u v : s.Assignment}
    (zero : Packed.compile? policy [[0]] (some s.claim) = some u)
    (one : Packed.compile? policy [[1]] (some s.claim) = some v) (b : ℕ) :
    (∃ t : FreeM (monomial (Fin s.openingFields) SP1Field) (List Bytes),
      (¬ s.CombinedAboveError (fun w => ¬ (Committed.target policy s.claim claim w ∧
        Reader.run (fun i => (Opening.equiv s.claim (policy s.claim) w).get i) t = s.suffix w))) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 1 ≤ b :=
  s.oneByte_budget_iff found (by decide : ([[0]] : List Bytes) ≠ [[1]])
    (s.above_of_compiled [[0]] u zero) (s.above_of_compiled [[1]] v one) b

private def replay (s : Setup)
    (selected : Gadgets.ByteChunks.Reader.Program SP1Prime (policy s.claim).advice.queue)
    (hint : BitVec 8) (expectedEdits : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let some w := Packed.compile? policy [[hint]] (some s.claim) | throw (IO.userError "compilation failed")
  let w : s.Assignment := w
  unless s.suffix w == [[hint]] && BootChangePorts.count w.edits == expectedEdits do
    throw (IO.userError "wrong suffix or final edit count")
  let t ← record start s!"hint {hint.toNat}, {expectedEdits} edits, compiled"
  unless Committed.verify policy s.claim w (scan s 8) do
    throw (IO.userError "reference verifier rejected the opening")
  let t ← record t "eight full scans passed"
  let x := s.byte.read w
  let fields := Vector.ofFn fun i => (Combined.prove s.byte.room x (tape s i)).encode
  let t ← record t "nine dense proofs constructed and encoded"
  let proofs : Vector (Combined.Proof SP1Field 15) 9 := fields.map Combined.Proof.decode
  let coins (i : Fin 9) : s.byte.Tape := Combined.Tape.decode (tape s i).encode
  let encoding := Opening.equiv s.claim (policy s.claim)
  let wire := encoding w
  unless Opening.readEncoded s.claim (policy s.claim) wire == [[hint]] do
    throw (IO.userError "reader returned the wrong tape from the encoded opening")
  let answer := Opening.queueCell s.claim (policy s.claim) wire
  let reader := Gadgets.ByteChunks.Reader.decodeChecked (p := SP1Prime) (policy s.claim).advice.queue
  unless Gadgets.ByteChunks.Reader.run answer reader == [[hint]] &&
      Gadgets.ByteChunks.Reader.reads answer reader == 2 do
    throw (IO.userError "checked reader failed to recover the tape in two field reads")
  let addresses (t : Gadgets.ByteChunks.Reader.Program SP1Prime (policy s.claim).advice.queue) :=
    (PFunctor.FreeM.Path.positions t (PFunctor.FreeM.Path.ofHandler answer t)).map
      fun i => (Opening.queueAddress s.claim (policy s.claim) i).val
  let fixed := Gadgets.ByteChunks.Reader.decodeFixed (p := SP1Prime) (policy s.claim).advice.queue
  unless addresses reader == [5, 3] && addresses fixed == [0, 1, 3, 5] &&
      Gadgets.ByteChunks.Reader.run answer fixed == [[hint]] do
    throw (IO.userError "unexpected field addresses or fixed-schedule tape")
  unless addresses selected == [3] && Gadgets.ByteChunks.Reader.run answer selected == [[hint]] &&
      Gadgets.ByteChunks.Reader.reads answer selected == 1 do
    throw (IO.userError "publicly selected reader failed at address 3")
  let opened := encoding.symm wire
  let access := CleanArkLib.Extraction.access unifSpec (.pure ⟨⟩)
    (FieldReads.source policy (some s.claim))
  let code := CleanArkLib.Extraction.checkedProgram SP1Prime (policy s.claim).advice.queue
  let measured := access.runWithCost code ⟨(), ⟨⟩, opened, [], []⟩
  unless measured.1 == some [[hint]] && measured.2 () == 2 do
    throw (IO.userError "ArkLib extractor and direct field reads disagree")
  let single := access.runWithCost (some <$> selected) ⟨(), ⟨⟩, opened, [], []⟩
  unless single.1 == some [[hint]] && single.2 () == 1 do
    throw (IO.userError "selected extractor and direct field read disagree")
  IO.println s!"hint {hint.toNat}, {single.2 ()} field read at {addresses selected}"
  unless s.byte.verify w opened (scan s 7) coins (fun i => proofs[i.val]) do
    throw (IO.userError "combined verifier rejected the opening")
  let t ← record t "seven residual scans and nine dense trials passed"
  let one : CleanArkLib.LogUp.Message SP1Field := Combined.fromMessageFields #v[1, 0, 0, 0, 0, 0]
  let forged := {proofs[1] with messages := Function.update proofs[1].messages 0 one}
  let q := Combined.statement s.byte.room x (tape s 1) forged
  if q.verify 0 forged.messages (tape s 1).coins then throw (IO.userError "accepted a forged first message")
  if hint == 0 then mutations s w
  let _ ← record t "negative checks passed"

/-- Compile the two existing guests under one checked policy. The full
configuration and counts are verified before either private byte is chosen. -/
def run : IO Unit := do
  let start ← IO.monoMsNow
  let some s := Practical.install? policy claim | throw (IO.userError "public installation failed")
  let ready ← IO.monoMsNow
  let some selected := FieldReads.oneByte? s.claim (policy s.claim).advice.queue
    | throw (IO.userError "expected a one-read program")
  let selectedAt ← record ready "selected a one-read program by testing three byte-free tapes"
  let supplied := { s.claim with publicInputs.hints := [[0]] }
  unless (FieldReads.oneByte? s.claim 3).isNone && (supplied.run? []).isSome &&
      (FieldReads.oneByte? supplied 2).isNone do
    throw (IO.userError "expected a different capacity and a public hint to block specialization")
  let capacities := (BootTables.Channels.plan s.claim layout).capacities
  let aux := Auxiliary.enumerate.val.map (Auxiliary.capacity s.claim layout)
  let src := BootTables.Channels.source s.claim layout
  let sites := ((BootTables.Channels.enumerate s.claim layout).val.map src.capacity).sum
  let rest := (s.byte.split.rest.map src.capacity).sum
  unless s.openingFields == 620003 && (capacities.map Prod.snd).sum == 48422 &&
      capacities.length == 70 && aux == [53, 514, 36, 34, 34, 35] &&
      s.byte.count == 25004 && s.byte.degreeBound == 5055 && s.byte.split.rest.length == 75 &&
      sites == 49128 && rest == 24124 && 8 * sites == 393024 && 7 * rest == 168868 &&
      9 * s.byte.count == 225036 && s.responseFields == 915725 && s.challengeFields == 569 do
    throw (IO.userError "public geometry or field budget changed")
  let _ ← record selectedAt "negative selection checks and public field counts"
  IO.println s!"public layout, {s.openingFields} opening fields, {s.byte.count} byte slots"
  IO.println s!"installed in {ready - start} ms"
  IO.println s!"reference, {8 * sites} scan positions, {s.openingFields} response fields"
  IO.println s!"combined, {7 * rest} scan positions, {9 * s.byte.count} byte positions, {s.responseFields} response fields"
  replay s selected 0 2
  replay s selected 1 5
  IO.println "PASS committed boot"

end SP1CleanTest.Core.BootElf.Protocol
