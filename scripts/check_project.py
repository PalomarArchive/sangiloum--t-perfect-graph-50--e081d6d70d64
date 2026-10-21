#!/usr/bin/env python3
"""Check the repository's module layout, dependency pins, and submission metadata.

These consistency checks complement Lean and Comparator; they are not a copy of
Palomar's complete submission validator.
"""

import argparse
import json
import os
from pathlib import Path
import re
import tomllib

import yaml


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def has_module_header(text):
    """Skip whitespace and ordinary nested comments before the first command."""
    position = 0
    while position < len(text):
        if text[position].isspace():
            position += 1
        elif text.startswith("--", position):
            end = text.find("\n", position)
            position = len(text) if end == -1 else end + 1
        elif text.startswith(("/-!", "/--"), position):
            return False
        elif text.startswith("/-", position):
            depth = 1
            position += 2
            while position < len(text) and depth:
                if text.startswith("/-", position):
                    depth += 1
                    position += 2
                elif text.startswith("-/", position):
                    depth -= 1
                    position += 2
                else:
                    position += 1
            if depth:
                return False
        else:
            return re.match(r"module\b", text[position:]) is not None
    return False


def check(root):
    sources = []
    for directory, subdirectories, files in os.walk(root):
        subdirectories[:] = [name for name in subdirectories
                             if name not in {".git", ".lake", "__pycache__"}]
        for name in files:
            if not name.endswith(".lean"):
                continue
            path = Path(directory) / name
            relative = path.relative_to(root)
            require(not path.is_symlink(), f"Lean source symlink: {relative}")
            text = path.read_text(encoding="utf-8")
            require(len(text.splitlines()) <= 10_000, f"Oversized Lean file: {relative}")
            if name != "lakefile.lean":
                require(has_module_header(text), f"Missing module header: {relative}")
            sources.append(relative)
    require(sources, "No Lean source files found")

    require((root / "lakefile.toml").is_file(), "Missing lakefile.toml")
    require(not (root / "lakefile.lean").exists(), "Keep exactly one Lake configuration")
    lakefile = tomllib.loads((root / "lakefile.toml").read_text())
    toolchain = (root / "lean-toolchain").read_text().strip()
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?", toolchain),
            "Pin a Lean release in lean-toolchain")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        require(package.get("type") == "git" and
                re.fullmatch(r"[0-9a-f]{40}", package.get("rev", "")),
                f"Dependency lacks an immutable Git pin: {package['name']}")
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    mathlib_requirement = next(p for p in lakefile["require"] if p["name"] == "mathlib")
    require(mathlib["inputRev"] == mathlib_requirement["rev"],
            "Mathlib manifest and lakefile disagree")

    config = json.loads((root / "comparator.json").read_text())
    for key in ("challenge_module", "solution_module"):
        require(LEAN_NAME.fullmatch(config[key]), f"Invalid module name: {key}")
        path = root / (config[key].replace(".", "/") + ".lean")
        require(path.is_file(), f"Missing {key}: {path.name}")
    require(set(config["permitted_axioms"]) == STANDARD_AXIOMS,
            "Comparator must allow exactly the three standard axioms")
    names = config["theorem_names"]
    require(names and len(names) == len(set(names)) and
            all(LEAN_NAME.fullmatch(name) for name in names),
            "Comparator theorem_names must be nonempty, valid, and distinct")
    challenge = root / (config["challenge_module"].replace(".", "/") + ".lean")
    text = challenge.read_text()
    require(len(text.splitlines()) <= 1_000 and challenge.stat().st_size <= 102_400,
            "Challenge exceeds the submission size limits")
    imports = re.findall(r"^(?:public\s+)?import\s+([^\n]+)", text, re.MULTILINE)
    require(imports == ["Mathlib"], "Challenge must import only Mathlib")

    metadata = yaml.safe_load((root / "formalization.yaml").read_text())
    require(metadata["version"] == "v0.4", "Unexpected formalization.yaml version")
    for key in ("name", "description", "authors", "responsible_maintainers", "license"):
        require(metadata["project"].get(key), f"Missing project metadata: {key}")
    for section in ("classification", "sources", "automation", "fidelity", "review"):
        require(metadata.get(section), f"Missing metadata section: {section}")
    require(metadata["status"]["sorry_count"] == 0 and
            metadata["status"]["sorry_in_definitions"] == 0,
            "Solution metadata must report no proof holes")
    require(set(metadata["status"]["axioms"]) == STANDARD_AXIOMS,
            "Metadata and standard axiom policy disagree")
    aligned = {entry["lean"] for entry in metadata["alignment"]["statements"]
               if entry.get("module") == config["solution_module"] and
               entry.get("status") == "proved"}
    require(set(names) <= aligned, "Compared theorems lack proved metadata alignment")
    print(f"Checked {len(sources)} Lean modules, dependency pins, and submission metadata")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    arguments = parser.parse_args()
    check(arguments.root.resolve())
