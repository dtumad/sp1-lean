"""Pin/provenance checks must reject drift without depending on prose snapshots."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_pins


class CheckoutTests(unittest.TestCase):
    def test_missing_dirty_and_moved_inherited_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            directory = root / "deps/Inherited"
            directory.mkdir(parents=True)
            manifest = root / "lake-manifest.json"
            pin = {"name": "Inherited", "rev": "0" * 40, "inherited": True}

            def record():
                manifest.write_text(json.dumps({"packagesDir": "deps", "packages": [pin]}))

            def git(*args):
                return subprocess.check_output(["git", "-c", "user.name=Test", "-c",
                    "user.email=test@example.invalid", "-c", "commit.gpgsign=false", *args],
                    text=True, cwd=directory).strip()

            record()
            self.assertIn("missing dependency checkout", check_pins.checkout_errors(root)[0])
            git("init", "--quiet")
            source = directory / "Test.lean"
            source.write_text("module\n")
            git("add", "Test.lean")
            git("commit", "--quiet", "-m", "test: pin a dependency")
            self.assertIn("expected", check_pins.checkout_errors(root)[0])
            pin["rev"] = git("rev-parse", "HEAD")
            record()
            (directory / "build.log").write_text("cache")
            self.assertEqual(check_pins.checkout_errors(root), [])
            for file in ("Local.lean", "native.c", "header file.h"):
                local = directory / file
                local.write_text("")
                self.assertEqual(check_pins.checkout_errors(root), [f"Inherited: untracked source {file}"])
                local.unlink()
            source.write_text("module\nimport Std\n")
            self.assertEqual(check_pins.checkout_errors(root), ["Inherited: tracked dependency edits"])


class PinTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                     "backends/arklib/lakefile.toml", "backends/arklib/lake-manifest.json",
                     "backends/arklib/lean-toolchain",
                     "scripts/provenance.json", "scripts/sail-config/sp1_rv64d_cfg.json",
                     "export/backend-gadgets/manifest.json", "tools/backend-gadgets/package.json",
                     "tools/backend-gadgets/package-lock.json",
                     "rust/sp1-comparison/Cargo.toml", "rust/sp1-comparison/Cargo.lock"):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(check_pins.ROOT / name, path)
        manifest = json.loads((self.root / "lake-manifest.json").read_text())
        for owner, name in (("Clean", "CompPoly"), ("Arklib", "VCVio")):
            shared = next(p for p in manifest["packages"] if p["name"] == name)
            upstream = self.root / ".lake/packages" / owner / "lake-manifest.json"
            upstream.parent.mkdir(parents=True)
            upstream.write_text(json.dumps({"packages": [shared]}))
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

    def test_matching_manifests_cannot_override_arklib(self):
        for path in ("lake-manifest.json", "backends/arklib/lake-manifest.json"):
            self.edit_json(path, lambda data: next(
                p for p in data["packages"] if p["name"] == "VCVio").update(rev="0" * 40))
        errors = check_pins.check(self.root)
        for label in ("boot", "standalone"):
            self.assertIn(f"{label}: VCVio: shared dependency must match Arklib's pin", errors)

    def test_standalone_cannot_gain_sail_transitively(self):
        boot = json.loads((self.root / "lake-manifest.json").read_text())
        sail = next(p for p in boot["packages"] if p["name"] == "Sail")
        self.edit_json("backends/arklib/lake-manifest.json", lambda data: data["packages"].append(
            dict(sail, inherited=True)))
        self.assertTrue(any("Sail runtime" in e for e in check_pins.check(self.root, source_only=True)))

    def test_standalone_must_use_boot_toolchain(self):
        (self.root / "backends/arklib/lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        self.assertIn("boot and standalone ArkLib adapter toolchains differ",
                      check_pins.check(self.root, source_only=True))

    def test_no_documentation_required(self):
        self.assertEqual(check_pins.check(self.root), [])

    def test_stale_backend_fixture_fails_before_build(self):
        path = "export/backend-gadgets/manifest.json"
        self.edit_json(path, lambda data: data.update(cleanRevision="0" * 40))
        errors = check_pins.check(self.root, source_only=True)
        self.assertTrue(any("backend fixture" in e for e in errors))

    def test_backend_reader_pin_must_match_fixture(self):
        self.edit_json("tools/backend-gadgets/package-lock.json",
                       lambda data: data["packages"]["node_modules/snarkjs"].update(version="0.0.0"))
        errors = check_pins.check(self.root, source_only=True)
        self.assertTrue(any("snarkjs" in e for e in errors))

    def test_backend_node_pin_must_match_lock(self):
        self.edit_json("tools/backend-gadgets/package-lock.json",
                       lambda data: data["packages"][""]["engines"].update(node="0.0.0"))
        self.assertTrue(any("Node" in e for e in check_pins.check(self.root, source_only=True)))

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

    def test_model_uses_one_library_and_default_elaborator(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        path.write_text(original + '\n[[lean_lib]]\nname = "Extra"\nsrcDir = ".lake/generated/sail"\n')
        self.assertTrue(any("only LeanRV64D" in e for e in check_pins.check(self.root)))
        path.write_text(original.replace(
            'name = "LeanRV64D"', 'name = "LeanRV64D"\nleanOptions.backward.do.legacy = true'))
        self.assertTrue(any("default elaborator" in e for e in check_pins.check(self.root)))

    def test_sail_build_covers_the_entire_tree(self):
        path = self.root / "lakefile.toml"
        path.write_text(path.read_text().replace('globs = ["LeanRV64D", "LeanRV64D.+"]',
                                                'globs = ["LeanRV64D"]'))
        self.assertTrue(any("every generated module" in e for e in check_pins.check(self.root)))

    def test_inherited_legacy_elaboration(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        for key, setting in (("[leanOptions]", "backward.do.legacy"),
                             ('name = "LeanRV64D"', "leanOptions.weak.backward.do.legacy")):
            with self.subTest(key=key):
                path.write_text(original.replace(key, f"{key}\n{setting} = true"))
                self.assertTrue(any("default elaborator" in e for e in check_pins.check(self.root)))

    def test_sail_runtime_must_remain_a_direct_dependency(self):
        path = self.root / "lakefile.toml"
        source = path.read_text()
        start = source.index('[[require]]\nname = "Sail"')
        path.write_text(source[:start] + source[source.index('[[require]]', start + 1):])
        self.edit_json("lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "Sail").update(inherited=True))
        self.assertTrue(any("Sail: missing direct" in e for e in check_pins.check(self.root)))

    def test_sail_generator_is_not_a_local_path(self):
        self.edit_json("scripts/provenance.json", lambda data:
                       data["sail"].update(compilerRepository="/tmp/compiler"))
        self.assertTrue(any("published compiler" in e for e in check_pins.check(self.root)))

    def test_standalone_checks_its_own_upstream_manifests_without_sail(self):
        packages = "backends/arklib/.lake/packages"
        shutil.move(self.root / ".lake/packages", self.root / packages)
        shutil.rmtree(self.model)
        self.assertEqual(check_pins.check(self.root, standalone_only=True), [])
        self.edit_json(f"{packages}/Arklib/lake-manifest.json", lambda data:
                       data["packages"][0].update(rev="0" * 40))
        errors = check_pins.check(self.root, standalone_only=True)
        self.assertTrue(any("must match Arklib" in e for e in errors))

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
