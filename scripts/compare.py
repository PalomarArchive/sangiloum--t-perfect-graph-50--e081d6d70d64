#!/usr/bin/env python3
"""Run the configured Comparator with the toolchain's independent NanoDa checker."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--inadvisably-no-sandbox", action="store_true",
                    help="Local diagnostic only; CI always uses the Linux sandbox")
arguments = parser.parse_args()
root = Path(__file__).resolve().parents[1]
lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=root, text=True).strip())
nanoda = lean.with_name("nanoda_bin")
if not nanoda.is_file():
    raise FileNotFoundError(f"The pinned Lean toolchain does not contain {nanoda.name}")
config = json.loads((root / "comparator.json").read_text())
config.pop("enable_nanoda", None)
config.setdefault("external_kernels", {})["nanoda"] = [str(nanoda)]
with tempfile.TemporaryDirectory(prefix="tperfect-comparator-") as directory:
    path = Path(directory) / "comparator.json"
    path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    command = ["lake", "comparator", "--config", str(path)]
    if arguments.inadvisably_no_sandbox:
        command.append("--inadvisably-no-sandbox")
    subprocess.run(command, cwd=root, check=True)
