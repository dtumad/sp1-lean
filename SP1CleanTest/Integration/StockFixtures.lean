module

public import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser

/-! # Read released Rust data when the selected comparison runs

Lake tracks Lean imports. Reading JSON at runtime also picks up changes to an existing
fixture when the executable is already built.
-/

public section

namespace SP1CleanTest.Integration.StockFixtures

/-- Load one JSON file relative to the release comparison suite. -/
def read (name : String) : IO Lean.Json := do
  let file := System.FilePath.mk "rust/sp1-comparison/tests/fixtures" / name
  let contents ← IO.FS.readFile file
  IO.ofExcept <| (Lean.Json.parse contents).mapError fun error => s!"{file}: {error}"

/-- Preserve the exact file bytes. Reject values that would wrap in the conversion. -/
def elfBytes (doc : Lean.Json) : Except String ByteArray := do
  let bytes ← doc.getObjValAs? (Array Nat) "elf"
  unless bytes.all (· < 256) do throw "out-of-range ELF byte"
  return ⟨bytes.map UInt8.ofNat⟩

end SP1CleanTest.Integration.StockFixtures
