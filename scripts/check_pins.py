#!/usr/bin/env python3
"""Check resolved dependencies and generated provenance, independently of documentation."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from lean_flags import load_lakefile

ROOT = Path(__file__).resolve().parents[1]
SAIL_MODEL_DIR = Path(".lake/generated/sail")


def sp1_pin_errors(cargo: str, locked: str, sp1: dict) -> list[str]:
    """Check every direct and transitive SP1 crate against the reviewed release."""
    errors = []
    version, revision = sp1["version"], sp1["revision"]
    repository = "https://github.com/succinctlabs/sp1"
    if not re.fullmatch(r"v\d+\.\d+\.\d+", version):
        errors.append("SP1 target must be a stable release")
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        errors.append("SP1 target must use a full commit")
    direct = re.findall(r"^(sp1-[\w-]+|slop-[\w-]+)\s*=\s*(.+)$", cargo, re.M)
    if not direct or len({name for name, _ in direct}) != len(direct):
        errors.append("missing or duplicate direct SP1 dependencies")
    for name, raw in direct:
        attributes = dict(re.findall(r'(\w+)\s*=\s*"([^"]+)"', raw))
        if (attributes.get("git") != repository or attributes.get("rev") != revision
                or any(key in attributes for key in ("path", "branch", "tag"))):
            errors.append(f"{name}: direct SP1 pin differs from release provenance")
    found = set()
    expected = f"git+{repository}?rev={revision}#{revision}"
    for block in locked.split("[[package]]"):
        fields = dict(re.findall(r'^(name|version|source) = "([^"]+)"$', block, re.M))
        name = fields.get("name", "")
        if not name.startswith(("sp1-", "slop-")) or name == "sp1-clean-comparison":
            continue
        if name in found:
            errors.append(f"{name}: duplicate locked SP1 package")
        found.add(name)
        if fields.get("source") != expected or fields.get("version") != version.removeprefix("v"):
            errors.append(f"{name}: locked SP1 pin differs from release provenance")
    if not {name for name, _ in direct} <= found:
        errors.append("direct SP1 dependencies missing from lockfile")
    return errors


def tree_hash(root: Path) -> tuple[str, int]:
    """Hash the generated model with paths, preserving the generator's historical digest."""
    files = [root / "LeanRV64D.lean", *sorted(
        path for path in (root / "LeanRV64D").rglob("*") if path.is_file())]
    digest = hashlib.sha256()
    for path in files:
        digest.update(path.relative_to(root).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).hexdigest().encode() + b"\n")
    return digest.hexdigest(), len(files)


def validate_sail(source, pins):
    """The digest includes paths and all files, including unexpected additions."""
    if source.is_symlink() or (source / "LeanRV64D").is_symlink():
        raise ValueError("Generated Sail inputs must not be symlinks")
    paths = [source / "LeanRV64D.lean", *sorted((source / "LeanRV64D").rglob("*"))]
    if any(path.is_symlink() for path in paths):
        raise ValueError("Generated Sail inputs must not contain symlinks")
    if tree_hash(source) != (pins["generatedTreeSha256"], pins["generatedFiles"]):
        raise ValueError("Generated Sail tree differs from provenance")
    if pins["moduleSystem"] and any(
        not path.read_text().startswith("module\n") for path in paths if path.is_file()
    ):
        raise ValueError("Expected module-mode Sail output")


def lake_package(root: Path, errors: list[str]) -> tuple[dict, dict]:
    """Check one Lake package using its own direct requirements and resolved graph."""
    def require(condition, message):
        if not condition:
            errors.append(f"{config['name']}: {message}")

    config = load_lakefile(root / "lakefile.toml")
    packages = json.loads((root / "lake-manifest.json").read_text())["packages"]
    manifest = {package["name"]: package for package in packages}
    require(len(manifest) == len(packages), "duplicate package in Lake manifest")
    requirements = config["require"]
    names = [item["name"] for item in requirements]
    require(len(set(names)) == len(names), "duplicate direct dependency")
    for name in ("Clean", "Arklib", "PolyFun"):
        require(name in names, f"{name}: missing direct dependency")
    for package in packages:
        name = package["name"]
        require(package.get("type") == "git", f"{name}: dependency must be a git pin")
        require(bool(re.fullmatch(r"[0-9a-f]{40}", package.get("rev", ""))),
                f"{name}: resolved revision must be a full commit")
        require(bool(package.get("url")), f"{name}: missing git repository")
        inherited = name not in names
        require(package.get("inherited") is inherited,
                f"{name}: manifest and lakefile disagree on direct dependencies")
    for dependency in requirements:
        name, revision = dependency["name"], dependency.get("rev", "")
        package = manifest.get(name, {})
        require(bool(package), f"{name}: missing resolved dependency")
        require(bool(dependency.get("git")) and "path" not in dependency,
                f"{name}: path dependencies are not reproducible")
        require(dependency.get("git", "").removesuffix(".git") == git_source(package)[0],
                f"{name}: repository URL mismatch")
        require(dependency.get("subDir") == package.get("subDir"),
                f"{name}: repository subdirectory mismatch")
        commit = bool(re.fullmatch(r"[0-9a-f]{40}", revision))
        require(commit or bool(re.fullmatch(r"v\d+\.\d+\.\d+(?:-rc\d+)?", revision)),
                f"{name}: use an exact commit or version tag, not a moving branch")
        require(revision == package.get("inputRev") and (not commit or revision == package.get("rev")),
                f"{name}: requested and resolved revisions disagree")

    # Lake combines each target flag with the package flag by disjunction.
    for target in [*config["lean_lib"], *config.get("lean_exe", [])]:
        required = config.get("requiresModuleSystem") or target.get("requiresModuleSystem")
        exception = config.get("allowNonModules") or target.get("allowNonModules")
        require(required is True and not exception,
                f"{target['name']}: strict module mode must cover every library and executable")
    return config, manifest


def git_source(package: dict) -> tuple:
    return package.get("url", "").removesuffix(".git"), package.get("subDir")


def check(root: Path, *, source_only: bool = False) -> list[str]:
    errors = []

    def require(condition, message):
        if not condition:
            errors.append(message)

    config, manifest = lake_package(root, errors)
    adapter = root / "backends/arklib"
    _, standalone = lake_package(adapter, errors)
    toolchain = (root / "lean-toolchain").read_text().strip()
    require(toolchain == (adapter / "lean-toolchain").read_text().strip(),
            "boot and standalone ArkLib adapter toolchains differ")
    for name in sorted(manifest.keys() & standalone.keys()):
        boot, backend = manifest[name], standalone[name]
        require(git_source(boot) == git_source(backend),
                f"{name}: boot and standalone ArkLib adapter sources differ")
        require(boot.get("rev") == backend.get("rev"),
                f"{name}: boot and standalone ArkLib adapter revisions differ")

    # Clean owns the complete shared dependency graph. Compare its checked-out manifest
    # rather than keeping a second list of transitive versions in this repository.
    if not source_only:
        clean_manifest = root / ".lake/packages/Clean/lake-manifest.json"
        try:
            shared = json.loads(clean_manifest.read_text())["packages"]
            for dependency in shared:
                name = dependency["name"]
                for label, graph in (("boot", manifest), ("standalone", standalone)):
                    resolved = graph.get(name, {})
                    require(dependency.get("type") == resolved.get("type") == "git" and
                            dependency.get("rev") == resolved.get("rev") and
                            git_source(dependency) == git_source(resolved),
                            f"{label}: {name}: shared dependency must match Clean's pin")
        except (OSError, ValueError, KeyError, TypeError) as error:
            errors.append(f"cannot inspect Clean's dependency pins: {error}; prepare Lake dependencies")

    # The generated program and its runtime must come from the same Clean revision.
    cargo = (root / "rust/sp1-comparison/Cargo.toml").read_text()
    backend = re.search(r'^clean_backend\s*=\s*\{([^}\n]+)\}', cargo, re.M)
    backend_pin = dict(re.findall(r'(\w+)\s*=\s*"([^"]+)"', backend[1])) if backend else {}
    clean = manifest.get("Clean", {})
    clean_rev = clean.get("rev")
    require(backend_pin.get("rev") == clean_rev and
            backend_pin.get("git", "").removesuffix(".git") == clean.get("url", "").removesuffix(".git") and
            "path" not in backend_pin,
            "Clean Rust backend must match the pinned Lean emitter")
    locked = (root / "rust/sp1-comparison/Cargo.lock").read_text()
    sources = [re.search(r'^source = "([^"]+)"', block, re.M) for block in
               locked.split("[[package]]") if re.search(r'^name = "clean_backend"$', block, re.M)]
    expected_source = f'git+{backend_pin.get("git", "")}?rev={clean_rev}#{clean_rev}'
    require(len(sources) == 1 and sources[0] is not None and sources[0][1] == expected_source,
            "locked Clean Rust backend differs from the Lean emitter")

    require(bool(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?", toolchain)),
            "Lean toolchain must name an exact release")
    provenance = json.loads((root / "scripts/provenance.json").read_text())
    sail, sp1 = provenance["sail"], provenance["sp1"]
    errors.extend(sp1_pin_errors(cargo, locked, sp1))
    for name, revision in [(key, sail[key]) for key in
                           ("compilerRevision", "modelRevision")]:
        require(bool(re.fullmatch(r"[0-9a-f]{40}", revision)), f"{name}: expected full commit")
    require(sail.get("moduleSystem") is True, "Sail must be generated in module mode")
    historical, previous, stock = sail["historicalStock"], sail["previousModelStock"], sail["currentStock"]
    for key in ("compilerRevision", "modelRevision", "baseSnapshot"):
        require(bool(re.fullmatch(r"[0-9a-f]{40}", historical[key])),
                f"historicalStock.{key}: expected full commit")
    require(historical["modelRevision"] == previous["modelRevision"] and
            historical["modelRepository"] == previous["modelRepository"],
            "stock compiler comparison requires the same model revision")
    for label, control in (("current", sail), ("historicalStock", historical), ("previousModelStock", previous)):
        require(bool(re.fullmatch(r"https://github.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", control["modelRepository"])),
                f"{label}: expected published model repository")
    for label, control in (("historicalStock", historical), ("previousModelStock", previous), ("currentStock", stock)):
        require(bool(re.fullmatch(r"[0-9a-f]{64}", control["configSha256"])),
                f"{label}: invalid configuration fingerprint")
    for label, control in (("previousModelStock", previous), ("currentStock", stock)):
        require(bool(re.fullmatch(r"[0-9a-f]{64}", control["generatedTreeSha256"])) and
                control["generatedFiles"] > 0, f"invalid {label} Sail fingerprint")
    require(bool(re.fullmatch(r"[0-9a-f]{64}", sail["generatedTreeSha256"])) and
            sail["generatedFiles"] > 0, "invalid generated Sail fingerprint")
    if not source_only:
        try:
            validate_sail(root / SAIL_MODEL_DIR, sail)
        except (OSError, ValueError) as error:
            errors.append(f"generated Sail tree: {error}; run python3 scripts/prepare_sail.py")
    config_hash = hashlib.sha256(
        (root / "scripts/sail-config/sp1_rv64d_cfg.json").read_bytes()).hexdigest()
    require(config_hash == sail["configSha256"], "Sail platform config differs from provenance")
    libraries = {library["name"]: library for library in config["lean_lib"]}
    for name in ("LeanRV64D", "LeanRV64DRvfi"):
        require(libraries[name].get("srcDir") == SAIL_MODEL_DIR.as_posix(),
                f"{name}: generated sources must use the prepared module-mode tree")
    options = {name: library.get("leanOptions", {}) for name, library in libraries.items()}
    require(options.get("SP1CoreTest") == options.get("SP1CleanTest"),
            "test libraries must carry identical Lean options")
    if "LeanRV64DRvfi" in libraries:
        expected = dict(options["LeanRV64D"])
        expected["backward"] = {"do": {"legacy": True}}
        require(options["LeanRV64DRvfi"] == expected,
                "RvfiDii options must differ only by backward.do.legacy")
        require(libraries["LeanRV64DRvfi"].get("roots") == ["LeanRV64D.RvfiDii"],
                "legacy do workaround must be confined to RvfiDii")
    for name, opts in options.items():
        if name not in {"SP1CoreTest", "SP1CleanTest", "LeanRV64D", "LeanRV64DRvfi"}:
            require("linter" not in opts and "linter" not in opts.get("weak", {}),
                    f"{name}: linters belong at package level")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true",
                        help="check pinned inputs without requiring prepared generated output")
    args = parser.parse_args()
    try:
        errors = check(ROOT, source_only=args.source_only)
    except (OSError, ValueError, KeyError, TypeError) as error:
        errors = [f"invalid dependency/provenance data: {error}"]
    for error in errors:
        print(f"FAIL: {error}", file=sys.stderr)
    if not errors:
        print("PASS: dependency pins, generated provenance and Lake configuration agree")
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
