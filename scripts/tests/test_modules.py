"""Exercise the source checks without a Lake build or a generated model."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_modules as modules


class ModuleChecks(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.rules = "1 Math SP1Clean/\n9 Export SP1Clean/Export/\n"
        self.write("scripts/layering.txt", self.rules + "0 - ToClean/\n0 - SP1ToMathlib/\n")
        self.write("scripts/layering_allowlist.txt", "")
        for name in ("ToClean", "SP1ToMathlib"):
            self.write(name + ".lean", f"module\npublic import {name}.Basic")
            self.write(name + "/Basic.lean", "module")
        self.write("SP1Clean.lean", """module
          public /- header -/ import SP1Clean.Core
          public import SP1Clean.Export.Run""")
        self.write(modules.CORE, "module\npublic import SP1Clean.Math.Word")
        self.word = "SP1Clean/Math/Word.lean"
        self.run_module = "SP1Clean/Export/Run.lean"
        self.write(self.word, "module\nnamespace SP1Clean.Math")
        self.write(self.run_module, "module\nimport SP1Clean.Math.Word")

    def write(self, path, body):
        dest = self.root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(body + "\n")

    def check(self):
        files, core = modules.check_indices(self.root)
        return modules.check_layers(self.root, files, core)

    def test_comments_do_not_supply_imports(self):
        self.write(self.word, """module
        /- /- nested -/
        import SP1Clean.Export.Run
        -/
        def msg := "import SP1Clean.Bad" """)
        self.assertEqual(self.check(), (4, 0, 0))
        self.write(modules.CORE, "module\n/-\nimport SP1Clean.Math.Word\n-/")
        with self.assertRaisesRegex(ValueError, "missing.*Math.Word"):
            self.check()

    def test_upward_edge_and_exact_exceptions(self):
        self.write(self.word, "module\nmeta -- proof\n import all/- hidden -/ SP1Clean.Export.Run")
        with self.assertRaisesRegex(ValueError, "upward.*Word.*Run"):
            self.check()
        self.write("scripts/layering_allowlist.txt", f"import {self.word} {self.run_module}  # test")
        self.assertEqual(self.check(), (4, 1, 0))
        self.write(self.word, "module\nnamespace SP1Clean.Export")
        with self.assertRaisesRegex(ValueError, "declares SP1Clean.Export"):
            self.check()
        self.write("scripts/layering_allowlist.txt", f"namespace {self.word} # test")
        self.assertEqual(self.check(), (4, 0, 1))

    def test_core_and_umbrella_are_one_inventory(self):
        self.write(modules.CORE, "module\nimport SP1Clean.Math.Word\nimport SP1Clean.Export.Run")
        with self.assertRaisesRegex(ValueError, "duplicate.*Export.Run"):
            self.check()
        self.write("SP1Clean.lean", "module\npublic import SP1Clean.Core")
        with self.assertRaisesRegex(ValueError, "Core.lean.*extra.*Export.Run"):
            self.check()
        self.write("ToClean.lean", "module\nimport ToClean.Basic\nimport ToClean.NoSuchFile")
        with self.assertRaisesRegex(ValueError, "dangling.*NoSuchFile"):
            self.check()

    def test_unclassified_or_unreadable_sources_fail(self):
        for source, message in [("import SP1Clean.Missing", "unclassified.*Missing"),
                                ("import SP1CleanTest.Example", "unclassified.*Example"),
                                ("public import «Unknown»", "unknown Lean import"),
                                ("import /- unfinished", "unclosed Lean comment")]:
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, message):
                self.write(self.word, "module\n" + source)
                self.check()

    def test_longest_pattern_and_unmapped_paths(self):
        self.write("scripts/layering.txt", self.rules + "5 Soundness SP1Clean/Export/*Proof.lean")
        rules = modules.load_strata(self.root)
        self.assertEqual(modules.classify("SP1Clean/Export/AProof.lean", rules), (5, "Soundness"))
        self.assertEqual(modules.classify(self.run_module, rules), (9, "Export"))
        with self.assertRaisesRegex(ValueError, "no stratum"):
            self.check()


if __name__ == "__main__":
    unittest.main()
