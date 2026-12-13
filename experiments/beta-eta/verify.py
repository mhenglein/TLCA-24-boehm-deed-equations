"""Compile the separate literate companion and audit it without changing the β package."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal"
SOURCE = FORMAL / "FrontierResearch/BetaEta/Variant.lean.md"
ENV = {**os.environ, "LEAN_NUM_THREADS": "2"}

# This check is separate from formal/audit.json. Inspect the actual constants
# of the extracted module, including helper theorems, after compilation.
AUDIT = """import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Variant
open Lean
run_cmd do
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    unless mod == `Variant do continue
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "unexpected axiom {info.name}"
      unless info.isTheorem do continue
      let deps ← collectAxioms info.name
      IO.println s!"CHECK {info.name} {String.intercalate "," (deps.toList.map toString)}"
"""


def main() -> None:
    text = SOURCE.read_text()
    blocks = re.findall(r"^```lean\n(.*?)^```$", text, flags=re.M | re.S)
    if not blocks or text.count("```") != 2 * len(blocks):
        raise RuntimeError("Missing or malformed Lean block")
    lean_source = "\n".join(blocks)
    names = {"FrontierResearch.BetaEta." + name for name in
             re.findall(r"^theorem ([^ {]+)", lean_source, flags=re.M)}
    if "FrontierResearch.BetaEta.classification" not in names:
        raise RuntimeError("Missing classification")
    modules = re.findall(r"^import (FrontierResearch\.\w+)$", lean_source, flags=re.M)

    def lake(*args: str) -> str:
        return subprocess.check_output(["lake", *args], text=True, cwd=FORMAL, env=ENV,
                                       timeout=900).strip()

    version = lake("env", "lean", "--short-version")
    if "v" + version != (FORMAL / "lean-toolchain").read_text().strip():
        raise RuntimeError("Wrong Lean version " + version)
    lake("build", *("+" + name for name in modules))
    bindir = Path(lake("env", "lean", "--print-prefix")) / "bin"
    with tempfile.TemporaryDirectory(prefix="tlca24-beta-eta-") as tmp:
        base = Path(tmp)
        path = os.pathsep.join([tmp, lake("env", "printenv", "LEAN_PATH")])
        env = {**ENV, "LEAN_PATH": path}
        (base / "Variant.lean").write_text(lean_source)
        (base / "Audit.lean").write_text(AUDIT)
        lean = [str(bindir / "lean"), "-j2", "-DwarningAsError=true"]
        subprocess.run([*lean, "-o", "Variant.olean", "Variant.lean"],
                       cwd=base, env=env, check=True, timeout=240)
        rows = subprocess.check_output([*lean, "Audit.lean"], cwd=base, env=env, text=True,
                                       timeout=240)
        checked, axioms = set(), set()
        for line in rows.splitlines():
            if line.startswith("CHECK "):
                _, name, *rest = line.split()
                checked.add(name)
                if rest:
                    axioms.update(rest[0].split(","))
        if names - checked or axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"Coverage or axiom failure: {names - checked}, {axioms}")
        print(f"Compiled and audited {len(names)} theorems. Replaying Variant.", file=sys.stderr)
        subprocess.run([str(bindir / "leanchecker"), "--fresh", "Variant"],
                       cwd=base, env=env, check=True, timeout=1200)
    print(json.dumps(dict(status="PASS", summary="Variant compiled, audited and replayed",
                          lean=version, imports=modules, source_theorems=len(names),
                          axioms=sorted(axioms), threads=2,
                          extracted_sha256=hashlib.sha256(lean_source.encode()).hexdigest()),
                     sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except subprocess.TimeoutExpired as error:
        print(json.dumps(dict(status="UNKNOWN", summary=f"{Path(error.cmd[0]).name} timed out")))
        raise SystemExit(2)
