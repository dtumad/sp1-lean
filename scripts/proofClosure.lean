import Lean

/-! # Proof closure of the headline results

The report follows declaration types, definition bodies, constructors and theorem proofs.
It also computes the closure without theorem proofs to measure how many declarations the
proofs alone reach. Test roots contribute dependencies to the production inventory. Pinned
external declarations are boundary nodes.

This is a report for retiring code that no headline result uses. It is neither a gate nor a proof.
A module outside the closure may still guard a distinct claim through a test, or be planned
material for an open obligation; deleting it is a reviewed decision. Proof terms do not record
every lemma a tactic consulted: a definitional (`rfl`) simp lemma can rewrite by unfolding and leave
no constant behind. Such a lemma may be reported unreachable although a live proof names it, so a
deletion is only established by rebuilding its consumers.

Run through `scripts/proof_closure.py`. It adds imports for the selected roots and sets
`PROOF_CLOSURE_OUT` and optionally `PROOF_CLOSURE_ROOTS` (comma-separated declaration names).
-/

open Clean

namespace ProofClosureAudit

open Lean

/-- The four README entry points together with the native trace and its machine. -/
def defaultRoots : Array Name := #[
  ``CleanArkLib.Counter.language_iff,
  ``SP1Clean.Export.NativeShard.SpatialReads.Payload.exact_execution,
  ``SP1Clean.Export.BootTables.Public.elf_executes_iff,
  ``SP1Clean.Export.BootTables.Practical.Setup.same_tapes,
  ``SP1Clean.Soundness.Shard.sail_trace,
  ``SP1Clean.Soundness.Shard.statement_iff,
  ``SP1Clean.FormalModel.Shard.AdmissibleExecution,
  ``SP1Clean.FormalModel.Shard.sp1Machine,
  ``Air.Flat.Realizes]

/-- The owning module is used rather than the namespace, which is decoupled from paths. -/
def moduleOf (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.moduleNames[index.toNat]!
  | none => env.mainModule

/-- Repository modules are traversed; pinned upstream declarations are boundary nodes. -/
def localModule (name : Name) : Bool :=
  [`SP1Clean, `ToClean, `SP1ToMathlib, `BootTables, `BootR1CS, `CleanArkLib].any
    (·.isPrefixOf name)

/-- Iterative traversal of types, values (including theorem proofs) and constructors. -/
def closure (env : Environment) (roots : List Name) (proofs : Bool) : Except String NameSet := do
  let mut pending := roots
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throw s!"missing declaration: {name}"
    let owner := moduleOf env name
    if localModule owner || Name.isPrefixOf `SP1CleanTest owner then
      pending := info.type.getUsedConstants.toList ++ pending
      if proofs || !info.isTheorem then
        if let some value := info.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
      if let .inductInfo declaration := info then
        pending := declaration.ctors ++ pending
  return seen

def report (env : Environment) (roots : Array Name) : Except String Json := do
  let seen ← closure env roots.toList true
  let statements ← closure env roots.toList false
  let proofOnly := seen.toList.countP fun name =>
    !statements.contains name && localModule (moduleOf env name)
  let reachable := seen.toList.filterMap fun name =>
    let owner := moduleOf env name
    if localModule owner then
      some (Json.mkObj [("name", toJson name.toString), ("module", toJson owner.toString)])
    else none
  let modules := env.header.moduleNames.filter localModule
  let unreachable := env.const2ModIdx.fold (init := #[]) fun acc name index =>
    let owner := env.header.moduleNames[index.toNat]!
    if localModule owner && !seen.contains name then
      acc.push (Json.mkObj [("name", toJson name.toString), ("module", toJson owner.toString)])
    else acc
  return Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("roots", toJson (roots.map Name.toString)),
    ("proofOnly", toJson proofOnly),
    ("modules", toJson (modules.map Name.toString)),
    ("reachable", Json.arr reachable.toArray),
    ("unreachable", Json.arr unreachable)]

run_cmd do
  let env ← Lean.getEnv
  let some destination ← IO.getEnv "PROOF_CLOSURE_OUT"
    | throwError "PROOF_CLOSURE_OUT is required; use scripts/proof_closure.py"
  let roots := match ← IO.getEnv "PROOF_CLOSURE_ROOTS" with
    | some text => (text.splitOn ",").filter (· ≠ "") |>.map String.toName |>.toArray
    | none => defaultRoots
  match report env roots with
  | .error message => throwError message
  | .ok result => IO.FS.writeFile destination (result.compress ++ "\n")

end ProofClosureAudit
