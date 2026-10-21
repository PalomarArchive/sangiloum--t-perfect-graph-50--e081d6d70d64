#!/usr/bin/env python3
"""Reject nonstandard axioms in the public theorem and all Comparator results."""

import json
from pathlib import Path
import re
import subprocess
import tempfile


root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_text())
module = config["solution_module"]
names = list(dict.fromkeys([
    "TPerfect.theoremA", *config["theorem_names"]
]))
name_pattern = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
if not all(name_pattern.fullmatch(name) for name in [module, *names]):
    raise ValueError("Invalid Lean name in Comparator configuration")
declarations = ", ".join("``" + name for name in names)
probe = f"""module
import TPerfect.TheoremA
import {module}
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in #[{declarations}] do
    let used ← Lean.collectAxioms declaration
    let forbidden := used.filter (fun name => !permitted.contains name)
    unless forbidden.isEmpty do
      throwError m!"{{declaration}} uses forbidden axioms: {{forbidden}}"
    logInfo m!"{{declaration}}: {{used}}"
"""
with tempfile.TemporaryDirectory(prefix="tperfect-axioms-") as directory:
    path = Path(directory) / "Audit.lean"
    path.write_text(probe, encoding="utf-8")
    subprocess.run(["lake", "env", "lean", str(path)], cwd=root, check=True)
