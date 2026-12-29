#!/usr/bin/env python3
"""Executable adversarial fixtures, kept outside every released library.

Run with `lake env python3 scripts/test_trust_integration.py` at the root. For the
standalone scanner run `lake env python3 ../../scripts/test_trust_integration.py --scope arklib`
under backends/arklib. The temporary modules deliberately contain admissions and axioms.
Their source and compiled output stay outside the project roots.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import check_trust as trust
from lake_build import build_complete


def check_capstone_safety(root, env):
    """Exercise the production traversal on a module-mode import with unrelated namespace."""
    fixture = root / "BootR1CS" / "SafetyFixture.lean"
    fixture.parent.mkdir()
    fixture.write_text("""module
public import Lean

namespace ContractFixture
private opaque base : Nat := 0
private def descend : Nat → Nat
  | 0 => base
  | n + 1 => descend n
public def throughPrivate (n : Nat) := descend n
private partial def uncheckedRec : Nat → Nat
  | 0 => 0
  | n + 1 => uncheckedRec n
public def throughPartial (n : Nat) := uncheckedRec n
public unsafe def unchecked (n : Nat) := n
end ContractFixture
""")
    subprocess.run(["lean", "-R", str(root), "-o", str(fixture.with_suffix(".olean")), str(fixture)],
                   env=env, text=True, capture_output=True, check=True)
    # Keep the exact audit implementation and output handling. Only the imports and roots differ.
    audit = Path(__file__).with_name("capstoneContract.lean").read_text()
    traversal = audit[audit.index("def moduleOf (env : Environment)"):]
    for name, rejected in (("throughPrivate", None), ("unchecked", "unchecked"),
                           ("throughPartial", "uncheckedRec")):
        probe = root / f"{name}.lean"
        probe.write_text("import Lean\nimport BootR1CS.SafetyFixture\n"
                         "namespace CapstoneContractAudit\nopen Lean\n"
                         f"def roots : Array Name := #[``ContractFixture.{name}]\n" + traversal)
        output = probe.with_suffix(".json")
        run = subprocess.run(["lean", "-R", str(root), str(probe)], capture_output=True, text=True,
                             env={**env, "CAPSTONE_SURFACE_OUT": str(output)})
        diagnostics = run.stdout + run.stderr
        if rejected:
            assert run.returncode != 0 and not output.exists(), diagnostics
            assert "unsafe or partial declaration in capstone closure" in diagnostics, diagnostics
            assert f"ContractFixture.{rejected} (BootR1CS.SafetyFixture)" in diagnostics, diagnostics
        else:
            assert run.returncode == 0 and not diagnostics.strip(), diagnostics
            rows = json.loads(output.read_text())["declarations"]
            for dep in ("descend", "base"):
                assert any(row["local"] and row["module"] == "BootR1CS.SafetyFixture"
                           and row["name"].endswith(f".ContractFixture.{dep}")
                           and row["bodyFingerprint"] is not None for row in rows), dep


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=["main", "arklib"], default="main")
    scope = parser.parse_args().scope
    policy = trust.load_policy()
    scanner = trust.scanner_path(scope)
    fixtures = {
        "Clean": """import Lean
namespace NamesDoNotOwnModules
theorem ordinary : 1 = 1 := rfl
theorem addedWithoutRegistration : True := True.intro
end NamesDoNotOwnModules
""",
        "Tainted": """import Lean
namespace TrustFixture
private theorem hidden : False := by sorry
theorem inherited : False := hidden
axiom unknown : False
theorem transitive : 1 = 2 := False.elim unknown
axiom index : Nat
axiom inType : Fin (index + 1)
axiom mutualProof : True
mutual
  inductive Left : Type where
    | fromRight : Right → Left
    | tainted : True.intro = mutualProof → Left
  inductive Right : Type where
    | fromLeft : Left → Right
end
axiom Fake._native.native_decide.ax_1_extra : True
theorem fakeNative : True := Fake._native.native_decide.ax_1_extra
end TrustFixture
""",
        "Native": """import Lean
namespace TrustFixture
theorem computed : 1 = 1 := by native_decide
-- A proof using a normalized compiler certificate, even through a hidden helper.
private axiom slice._native.bv_decide.ax_1_1 : True
theorem viaSlice : True := slice._native.bv_decide.ax_1_1
end TrustFixture
""",
        "NativeAgain": """import Lean
namespace TrustFixtureAgain
theorem computed : True ∧ True := by
  have first : True := by native_decide
  have second : True := by native_decide
  exact ⟨first, second⟩
end TrustFixtureAgain
""",
        "ModulePrivate": """module
public import Lean

namespace ModuleTrustFixture
private axiom hiddenAxiom : False
public theorem inherited : False := hiddenAxiom
private theorem unreferenced : False := by sorry
public theorem computed : True := by native_decide
end ModuleTrustFixture
""",
        "ModuleFacade": """module
import TrustFixtures.ModulePrivate

namespace ModuleTrustFixture
public theorem throughPrivateImport : False := inherited
end ModuleTrustFixture
""",
    }
    with tempfile.TemporaryDirectory(prefix="sp1-trust-fixtures-") as tmp:
        root = Path(tmp)
        directory = root / "TrustFixtures"
        directory.mkdir()
        # PolyFun checks the build graph from the scanner's working directory.
        # Deliberately tainted declarations stay in their own Lake package.
        (root / "lean-toolchain").write_text((trust.package_dir(scope) / "lean-toolchain").read_text())
        (root / "lakefile.toml").write_text(
            'name = "trust-fixtures"\n[[lean_lib]]\nname = "TrustFixtures"\nglobs = ["TrustFixtures.+"]\n'
        )
        for name, source in fixtures.items():
            (directory / f"{name}.lean").write_text(source)
        roots = [f"TrustFixtures.{name}" for name in fixtures]
        build = subprocess.run(["lake", "--no-cache", "build", "TrustFixtures"], cwd=root,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if build.returncode or not build_complete(build.stdout):
            raise RuntimeError(f"incomplete fixture build: {build.stdout}")
        path = os.pathsep.join([str(root / ".lake/build/lib/lean"), str(root), os.environ["LEAN_PATH"]])
        env = {**os.environ, "LEAN_PATH": path}
        args = ["lean", "--run", str(scanner)]
        for module in roots:
            args.extend(["--root", module])
        raw = root / "report.json"
        run = subprocess.run(args + ["--out", str(raw)], cwd=root, env=env, text=True, capture_output=True)
        if run.returncode:
            raise RuntimeError(run.stdout + run.stderr)
        entries = trust.validate_report(json.loads(raw.read_text()), roots, roots, run.stdout)
        by_name = {e["name"]: e for e in entries}
        assert "sorryAx" in by_name["TrustFixture.inherited"]["axioms"]
        assert any("hidden" in e["name"] and "sorryAx" in e["axioms"] for e in entries)
        assert "TrustFixture.unknown" in by_name["TrustFixture.transitive"]["axioms"]
        assert "TrustFixture.index" in by_name["TrustFixture.inType"]["axioms"]
        assert "TrustFixture.mutualProof" in by_name["TrustFixture.Right"]["axioms"]
        assert "TrustFixture.Fake._native.native_decide.ax_1_extra" in by_name["TrustFixture.fakeNative"]["axioms"]
        assert any(v["declaration"] == "TrustFixture.fakeNative"
                   for v in trust.evaluate(entries, "test", policy)[1])
        clean = [e for e in entries if e["module"] == "TrustFixtures.Clean"]
        assert len(clean) >= 2 and not trust.evaluate(clean, scope, policy)[1]
        for name in ("TrustFixture.computed", "TrustFixtureAgain.computed",
                     "ModuleTrustFixture.computed"):
            native = [by_name[name]]
            owner = ("_private.TrustFixtures.ModulePrivate.0." + name
                     if name == "ModuleTrustFixture.computed" else name)
            assert native[0]["axioms"] == [owner + "._native.native_decide"], native
            assert trust.evaluate(native, scope, policy)[1]
            assert not trust.evaluate(native, "test", policy)[1]
        via_slice = [by_name["TrustFixture.viaSlice"]]
        assert any(ax.endswith("slice._native.bv_decide") for ax in via_slice[0]["axioms"]), via_slice
        assert trust.evaluate(via_slice, scope, policy)[1]
        assert not trust.evaluate(via_slice, "test", policy)[1]
        hidden = [e for e in entries if e["name"].endswith("ModuleTrustFixture.hiddenAxiom")]
        assert len(hidden) == 1
        hidden_name = hidden[0]["name"]
        assert hidden_name in by_name["ModuleTrustFixture.inherited"]["axioms"]
        violations = trust.evaluate(entries, scope, policy)[1]
        assert any(v["declaration"].endswith("ModuleTrustFixture.unreferenced")
                   and v["axiom"] == "sorryAx" for v in violations)
        assert any(v["declaration"] == "ModuleTrustFixture.inherited"
                   and v["axiom"] == hidden_name for v in violations)
        # Import only the facade: its non-public dependency and hidden proof body must
        # still be traversed. This uses the pinned upstream scanner unchanged.
        facade = ["TrustFixtures.ModuleFacade"]
        run = subprocess.run(["lean", "--run", str(scanner), "--root", facade[0],
                              "--out", str(raw)], cwd=root, env=env, text=True,
                             capture_output=True, check=True)
        exposed = trust.validate_report(json.loads(raw.read_text()), facade, facade, run.stdout)
        assert any(e["name"] == "ModuleTrustFixture.throughPrivateImport"
                   and hidden_name in e["axioms"] for e in exposed)
        missing = subprocess.run(["lean", "--run", str(scanner), "--root", "TrustFixtures.Missing"],
                                 cwd=root, env=env, text=True, capture_output=True)
        assert missing.returncode != 0
        # A stale import must not count as a successful audit. In report mode
        # PolyFun still returns a report to help diagnose incremental builds.
        clean_file = directory / "Clean.lean"
        clean_file.write_text(clean_file.read_text() + "\naxiom stale : False\n")
        stale = root / "stale.json"
        run = subprocess.run(args + ["--out", str(stale)], cwd=root, env=env, text=True, capture_output=True)
        if run.returncode:
            raise RuntimeError(run.stdout + run.stderr)
        report = json.loads(stale.read_text())
        assert report.get("buildCurrent") is False, run.stdout + run.stderr
        try:
            trust.validate_report(report, roots, roots, run.stdout)
        except ValueError as error:
            assert "current build" in str(error), error
        else:
            raise AssertionError("accepted a stale scanner report")
        if scope == "main":
            check_capstone_safety(root, env)
    print("PASS: compiled trust fixtures (private/transitive/type/mutual/native/coverage/module/freshness)")


if __name__ == "__main__":
    main()
