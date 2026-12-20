module

public import SP1CleanTest.Alignment.Support.SharedAssemblyExport
public import SP1CleanTest.Alignment.Support.InstalledAssemblyReference
public import SP1CleanTest.Alignment.Support.OrdinaryAssemblyFixture
public import SP1CleanTest.Alignment.Support.HintProgramFixture
public import SP1CleanTest.Alignment.Support.EnterAssemblyFixture

/-! # Finite mixed-program export instances

Ordinary local cuts, repeated queue observations and constrained ENTER replay use the same
installed inventory and native reference format. Rust independently executes their programs.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.MixedAssemblyExport

open Lean Circuit SP1Clean SP1Clean.Export.InstalledAssembly InstalledAssembly InstalledAssemblyReference

/-- Independently located finite cuts and host programs, with complete boundary observations. -/
@[expose] def instances : List (String × Except String (Context × List Seed × SP1PublicIO SP1Field)) :=
  [("installed_ordinary", OrdinaryAssembly.prepare),
   ("installed_ordinary_prefix", OrdinaryAssembly.prepare 0 2),
   ("installed_ordinary_suffix", OrdinaryAssembly.prepare 2 7),
   ("installed_ordinary_empty", OrdinaryAssembly.prepare 9 0),
   ("installed_hints_empty", HintProgram.prepare 0),
   ("installed_hints_tail", HintProgram.prepare 9),
   ("installed_hints_aligned", HintProgram.prepare 16),
   ("installed_enter", EnterAssembly.prepare 2),
   ("installed_enter_once", EnterAssembly.prepare 0)]

/-- Native rows and the full physical ledger; endpoint and terminal mutations must reject. -/
@[expose] def reference (context : Context) (consumers : List Seed) (header : SP1PublicIO SP1Field) : IO Json := do
  let prepared ← match InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let base : fields input.size SP1Field := ⟨input, rfl⟩
  let some terminal := prepared.samples[88]?
    | throw (IO.userError "missing bank terminal")
  let changed := Vector.ofFn fun index : Fin input.size =>
    input[index] + if index.val == terminal.offset then 1 else 0
  let cases ← [
      ("honest", header, base, true),
      ("wrong-final-clock", { header with final_clk_0_16 := header.final_clk_0_16 + 1 }, base, false),
      ("changed-terminal-clock", header, changed, false)].mapM
      fun (name, publicInput, privateInput, expected) =>
        installedCase context prepared name publicInput privateInput expected
  return Json.mkObj [("cases", toJson cases), ("inventory", installedInventory context)]

/-- Emit only through Clean's built-in backend and record the checked Lean witness. -/
@[expose] def write (state : IO.Ref SharedAssemblyExport.State) (out : System.FilePath) : IO Unit := do
  for (name, prepared) in instances do
    let (context, consumers, header) ← match prepared with
      | .ok value => pure value
      | .error error => throw (IO.userError s!"{name}: {error}")
    match InstalledAssemblyExport.exportProgram context consumers with
    | .ok program => SharedAssemblyExport.write state out name program
    | .error error => throw (IO.userError s!"{name}: {error}")
    let value ← reference context consumers header
    IO.FS.writeFile (out / s!"{name}.reference.json") value.compress

end SP1CleanTest.Alignment.MixedAssemblyExport
