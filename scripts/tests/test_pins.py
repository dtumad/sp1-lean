"""Pin/provenance checks must reject drift without depending on prose snapshots."""

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_pins


class PinTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                     "backends/arklib/lakefile.toml", "backends/arklib/lake-manifest.json",
                     "backends/arklib/lean-toolchain",
                     "scripts/provenance.json", "scripts/sail-config/sp1_rv64d_cfg.json",
                     "rust/sp1-comparison/Cargo.toml", "rust/sp1-comparison/Cargo.lock"):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(check_pins.ROOT / name, path)
        manifest = json.loads((self.root / "lake-manifest.json").read_text())
        shared = next(p for p in manifest["packages"] if p["name"] == "CompPoly")
        clean_manifest = self.root / ".lake/packages/Clean/lake-manifest.json"
        clean_manifest.parent.mkdir(parents=True)
        clean_manifest.write_text(json.dumps({"packages": [shared]}))
        self.model = self.root / check_pins.SAIL_MODEL_DIR
        (self.model / "LeanRV64D").mkdir(parents=True)
        (self.model / "LeanRV64D.lean").write_text("module\npublic import LeanRV64D.Defs\n")
        (self.model / "LeanRV64D/Defs.lean").write_text("module\n@[expose] public def sample := 1\n")
        digest, count = check_pins.tree_hash(self.model)
        self.edit_json("scripts/provenance.json", lambda data: data["sail"].update(
            generatedTreeSha256=digest, generatedFiles=count))

    def edit_json(self, name, change):
        path = self.root / name
        content = json.loads(path.read_text())
        change(content)
        path.write_text(json.dumps(content))

    def test_boot_and_standalone_arklib_agree(self):
        self.edit_json("backends/arklib/lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "Arklib").update(rev="0" * 40))
        self.assertIn("Arklib: boot and standalone ArkLib adapter revisions differ", check_pins.check(self.root))

    def test_standalone_requirement_and_lock_can_agree_but_differ_from_boot(self):
        path = self.root / "backends/arklib/lakefile.toml"
        lock = "backends/arklib/lake-manifest.json"
        packages = json.loads((self.root / lock).read_text())["packages"]
        pin = next(p["rev"] for p in packages if p["name"] == "PolyFun")
        path.write_text(path.read_text().replace(pin, "0" * 40))
        self.edit_json(lock, lambda data: next(
            p for p in data["packages"] if p["name"] == "PolyFun").update(rev="0" * 40, inputRev="0" * 40))
        self.assertEqual(check_pins.check(self.root, source_only=True),
                         ["PolyFun: boot and standalone ArkLib adapter revisions differ"])

    def test_standalone_direct_import_cannot_rely_on_transitive_pin(self):
        path = self.root / "backends/arklib/lakefile.toml"
        text = path.read_text()
        start = text.index('[[require]]\nname = "PolyFun"')
        path.write_text(text[:start] + text[text.index("[[", start + 2):])
        self.edit_json("backends/arklib/lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "PolyFun").update(inherited=True))
        self.assertIn("clean-arklib: PolyFun: missing direct dependency",
                      check_pins.check(self.root, source_only=True))

    def test_standalone_checks_direct_dependency_source(self):
        path = self.root / "backends/arklib/lakefile.toml"
        original = path.read_text()
        lock = json.loads((path.parent / "lake-manifest.json").read_text())
        poly = next(p for p in lock["packages"] if p["name"] == "PolyFun")
        for before, after, error in [(poly["rev"], "main", "moving branch"),
                                     (poly["url"], "https://example.org/PolyFun", "URL mismatch"),
                                     ("requiresModuleSystem = true", "allowNonModules = true", "strict module mode")]:
            with self.subTest(error=error):
                path.write_text(original.replace(before, after, 1))
                errors = check_pins.check(self.root, source_only=True)
                self.assertTrue(any("clean-arklib:" in e and error in e for e in errors), errors)

    def test_standalone_lock_drift_before_fetching(self):
        path = "backends/arklib/lake-manifest.json"
        original = (self.root / path).read_text()
        for name, change, error in [
            ("PolyFun", dict(inherited=True), "direct dependencies"),
            ("CompPoly", dict(rev="0" * 40), "revisions differ"),
            ("CompPoly", dict(url="https://example.org/CompPoly"), "sources differ"),
            ("CompPoly", dict(subDir="other"), "sources differ"),
            ("CompPoly", dict(type="path"), "git pin"),
        ]:
            with self.subTest(change=change):
                (self.root / path).write_text(original)
                self.edit_json(path, lambda data: next(
                    p for p in data["packages"] if p["name"] == name).update(change))
                errors = check_pins.check(self.root, source_only=True)
                self.assertTrue(any(name in e and error in e for e in errors), errors)

    def test_standalone_must_keep_clean_dependencies(self):
        self.edit_json("backends/arklib/lake-manifest.json", lambda data: data.update(
            packages=[p for p in data["packages"] if p["name"] != "CompPoly"]))
        self.assertIn("standalone: CompPoly: shared dependency must match Clean's pin",
                      check_pins.check(self.root))

    def test_standalone_must_use_boot_toolchain(self):
        (self.root / "backends/arklib/lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        self.assertIn("boot and standalone ArkLib adapter toolchains differ",
                      check_pins.check(self.root, source_only=True))

    def test_no_documentation_required(self):
        self.assertEqual(check_pins.check(self.root), [])

    def test_wrong_resolved_commit(self):
        self.edit_json("lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "Clean").update(rev="0" * 40))
        self.assertTrue(any("revisions disagree" in e for e in check_pins.check(self.root)))

    def test_wrong_repository_even_with_matching_commit(self):
        self.edit_json("lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "Clean").update(url="https://example.org/other"))
        self.assertTrue(any("URL mismatch" in e for e in check_pins.check(self.root)))

    def test_transitive_path_dependency(self):
        self.edit_json("lake-manifest.json", lambda data: data["packages"].append(
            {"name": "hidden", "type": "path", "inherited": True, "rev": "0" * 40}))
        self.assertTrue(any("git pin" in e for e in check_pins.check(self.root)))

    def test_shared_dependency_override(self):
        # Both root files agree, but the override must still be rejected against Clean.
        clean = json.loads((self.root / ".lake/packages/Clean/lake-manifest.json").read_text())
        name = clean["packages"][0]["name"]
        self.edit_json("lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == name).update(rev="0" * 40))
        self.assertTrue(any("must match Clean's pin" in e for e in check_pins.check(self.root)))

    def test_generated_drift(self):
        with (self.model / "LeanRV64D.lean").open("a") as output:
            output.write("\n-- unreviewed generated edit\n")
        self.assertTrue(any("generated Sail tree" in e for e in check_pins.check(self.root)))

    def test_unprepared_clone_only_passes_explicit_source_check(self):
        shutil.rmtree(self.model)
        self.assertEqual(check_pins.check(self.root, source_only=True), [])
        self.assertTrue(any("prepare_sail.py" in e for e in check_pins.check(self.root)))

    def test_package_module_requirement_and_target_opt_outs(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        self.assertEqual(check_pins.check(self.root), [])
        for marker in ("requiresModuleSystem = true", "[[lean_lib]]", "[[lean_exe]]"):
            with self.subTest(marker=marker):
                change = ("requiresModuleSystem = false" if marker.startswith("requires")
                          else marker + "\nallowNonModules = true")
                path.write_text(original.replace(marker, change, 1))
                self.assertTrue(any("strict module mode" in e for e in check_pins.check(self.root)))

    def test_widened_rvfi_workaround(self):
        path = self.root / "lakefile.toml"
        path.write_text(path.read_text().replace(
            'roots = ["LeanRV64D.RvfiDii"]', 'roots = ["LeanRV64D.RvfiDii", "LeanRV64D.Step"]'))
        self.assertTrue(any("confined" in e for e in check_pins.check(self.root)))

    def test_rust_backend_pin_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.toml"
        text = path.read_text()
        clean = next(p for p in json.loads((self.root / "lake-manifest.json").read_text())["packages"]
                     if p["name"] == "Clean")
        path.write_text(text.replace(clean["rev"], "0" * 40))
        self.assertTrue(any("backend must match" in e for e in check_pins.check(self.root)))

    def test_rust_backend_lock_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        clean = next(p for p in json.loads((self.root / "lake-manifest.json").read_text())["packages"]
                     if p["name"] == "Clean")
        path.write_text(path.read_text().replace("#" + clean["rev"], "#" + "0" * 40))
        self.assertTrue(any("locked Clean Rust backend" in e for e in check_pins.check(self.root)))

    def test_direct_sp1_pin_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.toml"
        pin = json.loads((self.root / "scripts/provenance.json").read_text())["sp1"]["revision"]
        path.write_text(path.read_text().replace(pin, "0" * 40, 1))
        self.assertTrue(any("direct SP1 pin" in e for e in check_pins.check(self.root)))

    def test_locked_sp1_pin_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        pin = json.loads((self.root / "scripts/provenance.json").read_text())["sp1"]["revision"]
        path.write_text(path.read_text().replace("#" + pin, "#" + "0" * 40, 1))
        self.assertTrue(any("locked SP1 pin" in e for e in check_pins.check(self.root)))

    def test_wrong_sp1_repository(self):
        path = self.root / "rust/sp1-comparison/Cargo.toml"
        path.write_text(path.read_text().replace("https://github.com/succinctlabs/sp1",
                                                "https://example.org/sp1", 1))
        self.assertTrue(any("direct SP1 pin" in e for e in check_pins.check(self.root)))

    def test_sp1_release_must_be_stable(self):
        self.edit_json("scripts/provenance.json", lambda data: data["sp1"].update(version="v7.0.0-rc1"))
        self.assertTrue(any("stable release" in e for e in check_pins.check(self.root)))

    def test_sp1_release_version_matches_lock(self):
        self.edit_json("scripts/provenance.json", lambda data: data["sp1"].update(version="v99.0.0"))
        self.assertTrue(any("locked SP1 pin" in e for e in check_pins.check(self.root)))

    def test_missing_sp1_lock_package(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        blocks = path.read_text().split("[[package]]")
        path.write_text("[[package]]".join(b for b in blocks if '\nname = "sp1-core-machine"\n' not in b))
        self.assertTrue(any("missing from lockfile" in e for e in check_pins.check(self.root)))

    def test_duplicate_sp1_lock_package(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        blocks = path.read_text().split("[[package]]")
        block = next(b for b in blocks if '\nname = "sp1-core-machine"\n' in b)
        path.write_text(path.read_text() + "[[package]]" + block)
        self.assertTrue(any("duplicate locked SP1" in e for e in check_pins.check(self.root)))


if __name__ == "__main__":
    unittest.main()
