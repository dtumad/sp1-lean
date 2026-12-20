module

public import SP1CleanTest.Alignment.Support.HostProgramFixture
import SP1CleanTest.Core.HintReadFixtures

/-! # Complete active HINT_READ assembly fixture

The shared constructor records the complete source/target and every padded word. The sixteen-byte
case pads three RAM boundary/check rows to four; the twenty-four-byte case pads three nonfinal
word consumers. All scheduling and padding use Clean's built-in machinery.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.HintReadAssembly
open Circuit SP1Clean SP1Clean.Semantics SP1Clean.Soundness
open SP1CleanTest.Alignment.InstalledAssembly
open SP1Clean.Export.InstalledAssembly

private abbrev image := SP1CleanTest.Core.HintReadFixtures.image
private abbrev bytes := SP1CleanTest.Core.HintReadFixtures.bytes
private def source (length : ℕ) : ExecutionSnapshot where
  sail := {
    registers := (((Semantics.configuredState 131072).regs.insert .x5 241).insert .x10 65536).insert
      .x11 (BitVec.ofNat 64 length)
    memory := image.initialMemory.writeBytes 65536
      (List.replicate (8 * HintQueue.wordCount (bytes length)) 255) }
  host := { io := { hints := [bytes length] } }
  clock := 9

/-- Public endpoints of one continuing HINT_READ call at clock nine. -/
@[expose] def header : SP1PublicIO SP1Field := SP1StateBoundary.ofEndpoints 9 131072 273 131076 0 default

/-- Construct all physical consumers from the shared semantic host-step constructor. -/
def prepare (length : ℕ) : Except String (Context × List Seed) := do
  let (context, consumers, _) ← HostProgram.prepare [.ecall] (source length) default
  return (context, consumers)

end SP1CleanTest.Alignment.HintReadAssembly
