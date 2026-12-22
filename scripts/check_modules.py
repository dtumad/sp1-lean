#!/usr/bin/env python3
"""Check the three production indices, core index and import boundaries from docs/layering.md."""
import argparse
from collections import Counter
from fnmatch import fnmatchcase
from pathlib import Path
import re
import sys

from ci.validation import imports

ROOT = Path(__file__).resolve().parents[1]
TREES = ("SP1Clean", "ToClean", "SP1ToMathlib")
CORE = "SP1Clean/Core.lean"
CORE_MAX = 6
INDICES = {CORE, *(tree + ".lean" for tree in TREES)}
# A subnamespace can describe a concept in several strata. Check only the conventional pillars.
PILLARS = {"Math", "Model", "Semantics", "Circuits", "Extracted", "FormalModel", "Native",
           "Proofs", "Faithful", "Soundness", "Composition", "Export"}
NAMESPACE = re.compile(r"^namespace\s+SP1Clean\.([A-Za-z0-9_]+)", re.MULTILINE)


def entries(path):
    for number, raw in enumerate(path.read_text().splitlines(), 1):
        words = raw.partition("#")[0].split()
        if words:
            yield number, words


def load_strata(root=ROOT):
    rules = []
    path = root / "scripts/layering.txt"
    for i, words in entries(path):
        if len(words) != 3:
            raise ValueError(f"{path}:{i}: expected stratum, pillar and path")
        level, pillar, pattern = words
        rules.append((pattern, int(level), pillar))
    return sorted(rules, key=lambda rule: -len(rule[0]))


def classify(path, rules):
    """The longest matching prefix or glob wins. Paths are relative to the repository."""
    for pattern, level, pillar in rules:
        matches = fnmatchcase(path, pattern) if "*" in pattern else path.startswith(pattern)
        if matches:
            return level, pillar
    return None, None


def exceptions(root):
    edges, namespaces = set(), set()
    path = root / "scripts/layering_allowlist.txt"
    for i, words in entries(path):
        if words[0] == "import" and len(words) == 3:
            edges.add((words[1], words[2]))
        elif words[0] == "namespace" and len(words) == 2:
            namespaces.add(words[1])
        else:
            raise ValueError(f"{path}:{i}: invalid layering exception")
    return edges, namespaces


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def dependencies(path, source):
    try:
        return list(imports(source))
    except ValueError as error:
        raise ValueError(f"{path}: {error}") from error


def check_indices(root):
    """Count direct imports and imports through SP1Clean.Core, retaining duplicates."""
    files = set()
    core = dependencies(CORE, (root / CORE).read_text())
    for tree in TREES:
        index = tree + ".lean"
        actual = {p.relative_to(root).as_posix() for p in (root / tree).rglob("*.lean")}
        if not actual:
            raise ValueError(f"empty or missing production tree {tree}")
        indexed = dependencies(index, (root / index).read_text())
        if tree == "SP1Clean" and module(CORE) in indexed:
            indexed.extend(core)
        counts = Counter(m for m in indexed if m == tree or m.startswith(tree + "."))
        expected = set(map(module, actual))
        for problem, names in [("missing", expected - counts.keys()),
                               ("dangling", counts.keys() - expected),
                               ("duplicate", {m for m, count in counts.items() if count > 1})]:
            if names:
                raise ValueError(f"{index}: {len(names)} {problem} imports: {sorted(names)[:20]}")
        files.update(actual)
    return files, set(core)


def check_layers(root, files, core):
    rules = load_strata(root)
    edges, namespaces = exceptions(root)
    layers = {path: classify(path, rules) for path in files - INDICES}
    expected = set()
    for path, (level, pillar) in sorted(layers.items()):
        if level is None:
            raise ValueError(f"{path}: no stratum in scripts/layering.txt")
        if path.startswith("SP1Clean/") and level <= CORE_MAX:
            expected.add(module(path))
        src = (root / path).read_text()
        ns = NAMESPACE.search(src)
        if ns and pillar != "-" and ns[1] in PILLARS and ns[1] != pillar and path not in namespaces:
            raise ValueError(f"{path}: declares SP1Clean.{ns[1]}, expected SP1Clean.{pillar}")
        for name in dependencies(path, src):
            if name.partition(".")[0] not in (*TREES, "SP1CleanTest"):
                continue
            target = name.replace(".", "/") + ".lean"
            other, _ = layers.get(target, (None, None))
            if other is None:
                raise ValueError(f"{path} imports missing or unclassified module {name}")
            if other > level and (path, target) not in edges:
                raise ValueError(f"upward import from {path} ({level}) to {target} ({other})")
    if core != expected:
        raise ValueError(f"{CORE}: missing {sorted(expected - core)[:20]}, extra {sorted(core - expected)[:20]}")
    return len(rules), len(edges), len(namespaces)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--roots-only", action="store_true", help="check production coverage before the compiled trust scan")
    args = parser.parse_args()
    try:
        files, core = check_indices(ROOT)
        print(f"PASS: root indices import all {len(files)} modules across {'/'.join(TREES)}")
        if not args.roots_only:
            rules, edges, namespaces = check_layers(ROOT, files, core)
            print(f"PASS: {rules} stratum rules, {edges} import and {namespaces} namespace exceptions, "
                  f"core index = {len(core)} modules")
    except (ValueError, OSError) as error:
        sys.exit(f"FAIL: {error}")


if __name__ == "__main__":
    main()
