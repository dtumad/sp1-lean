module

public import SP1Clean.Export.ElfMachineKey
public import Lean.Data.Json.FromToJson.Basic

/-! # Released supervisor key, polynomial evaluations and Merkle openings -/

public section

namespace SP1CleanTest.Integration.StockPreprocessing

open SP1Clean SP1Clean.Semantics SP1Clean.FormalModel
open SP1Clean.StockBasefold SP1Clean.FormalModel.StockPreprocessing
open CompPoly.CPolynomial.NTT

private def vector (n : Nat) (json : Lean.Json) : Except String (Vector F n) := do
  let a ← Lean.fromJson? (α := Array Nat) json
  if h : a.size = n then return (Vector.mk a h).map (fun x : Nat => (x : F))
  else throw s!"expected {n} field coordinates"

private def digest (doc : Lean.Json) (name : String) : Except String Digest := do
  vector 8 (← doc.getObjVal? name)

private def checkOpening (column : Array F) (tree : Digest) (opening : Lean.Json) : Except String Bool := do
  let index ← opening.getObjValAs? Nat "index"
  let value ← opening.getObjValAs? Nat "value"
  let siblings ← (← opening.getObjValAs? (List Lean.Json) "siblings").mapM (vector 8)
  let domain := CompPoly.CPolynomial.NTT.KoalaBear.domainOfLogN 23 (by decide)
  let actual := symbol domain column index
  let root := PerfectMerkleTree.climb nodeHash index (StockBasefold.hash #[actual]) siblings
  return index < 2^23 && siblings.length == 23 && actual == (value : F) && root == tree

private def checkCase (file : ByteArray) (doc : Lean.Json) : Except String Bool := do
  let variant ← doc.getObjValAs? String "variant"
  let file ← match variant with
    | "guest" => pure file
    | "data" => pure (file.set! 368 (file[368]! ^^^ 1))
    | "instruction" => pure <| (#[0x13,0,0,0] : Array UInt8).zipIdx.foldl (fun f xi => f.set! (176 + xi.2) xi.1) file
    | _ => throw "unknown key variant"
  let some image := Elf.supervisor? file | return false
  let rows := programRows image
  let outer ← digest doc "commitment"
  let stacked ← digest doc "stacked"
  let some start := StockProgramSetup.initial? (StockProgramSetup.messages image none) | return false
  let initial ← vector 14 (← doc.getObjVal? "initial")
  unless start.1.coeffs ++ start.2.coeffs == initial && compress stacked (shapeDigest rows.size) == outer do return false
  if variant == "data" then return true
  let tree ← digest doc "tree"
  unless compress tree (StockBasefold.hash #[23,1]) == stacked do return false
  let physical ← (← doc.getObjValAs? (Array Lean.Json) "program").mapM (vector 16)
  unless physical == Array.ofFn (fun i : Fin (programHeight rows.size) => programRow rows i.val) do return false
  let columns := stackedColumns rows
  let openings ← doc.getObjValAs? (List Lean.Json) "openings"
  return columns.size == 1 && columns[0]!.size == area rows.size && openings.length == 4 &&
    (← openings.allM (checkOpening columns[0]! tree))

private def trapSlots (file : ByteArray) : Bool := Id.run do
  let name := "__SUCCINCT_TRAP_CONTEXT".toUTF8.push 0
  let mut withTrap := file
  for (x,i) in name.data.zipIdx do withTrap := withTrap.set! (714 + i) x
  let address := 0x12345678fff0
  for i in [:8] do withTrap := withTrap.set! (464 + i) (UInt8.ofNat (address / 256 ^ i))
  let some config := Export.NativeShard.SpatialReads.Payload.supervisorConfig? withTrap .mprotect | return false
  let some trap := config.mprotect | return false
  return Elf.trapContext? withTrap == some (some address) && config.enable_untrusted_programs == 0 && !config.checkAir .mprotect &&
    trap.enable_trap_handler == 1 && trap.trap_context ==
      #v[#v[0xfff0,0x5678,0x1234], #v[0xfff8,0x5678,0x1234], #v[0,0x5679,0x1234]]

private def guestFile : Except String ByteArray := do
  let guest ← Lean.Json.parse (include_str "../../rust/sp1-comparison/tests/fixtures/public-output/core.json")
  return ⟨(← guest.getObjValAs? (Array Nat) "elf").map UInt8.ofNat⟩

private def reference : Except String Lean.Json :=
  Lean.Json.parse (include_str "../../rust/sp1-comparison/tests/fixtures/public-output/key.json")

/-- Full compact BaseFold computation, and sampled authenticated symbols of the actual
eight-million-leaf Core commitment. The two file mutations exercise separate setup inputs. -/
def check (_ : Unit) : Bool := (do
  let file ← guestFile
  let fixture ← reference
  let expected ← digest fixture "small"
  let domain := CompPoly.CPolynomial.NTT.KoalaBear.domainOfLogN 5 (by decide)
  let cols := Array.ofFn fun j : Fin 11 => Array.ofFn fun i : Fin 8 =>
    ((((j.val + 2) * (i.val + 3) + i.val * i.val) : Nat) : F)
  let cases ← fixture.getObjValAs? (List Lean.Json) "cases"
  return commit domain cols == expected && programHeight 65 == 96 && trapSlots file &&
    cases.length == 3 && (← cases.allM (checkCase file))
  : Except String Bool).toOption.getD false

/-- Evaluate every leaf at the pinned release parameters and compare the resulting key. -/
def checkFullKey (file : ByteArray) : Bool := (do
  let expected ← (← reference).getObjValAs? (List Lean.Json) "cases"
  let some guest := expected.head? | return false
  let some key := Export.NativeShard.SpatialReads.Payload.elfMachineKey? file .base | return false
  let initial ← vector 14 (← guest.getObjVal? "initial")
  return key.preprocessed_commit == (← digest guest "commitment") &&
    key.initial_global_cumulative_sum.x ++ key.initial_global_cumulative_sum.y == initial
  : Except String Bool).toOption.getD false

end SP1CleanTest.Integration.StockPreprocessing
