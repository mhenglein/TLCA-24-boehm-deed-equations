"""Check the βη module in isolation against its entries in the shared inventory."""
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
SOURCE = FORMAL / "FrontierResearch/BetaEta/Variant.lean"
ENV = {**os.environ, "LEAN_NUM_THREADS": "2"}

# Include generated helper theorems when checking for unexpected dependencies.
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
    lean_source = SOURCE.read_text(encoding="utf-8")
    inventory = json.loads((FORMAL / "audit.json").read_text(encoding="utf-8"))
    expected = {row["name"]: set(row["allowed_axioms"]) for row in inventory["declarations"]
                if row["name"].startswith("FrontierResearch.BetaEta.")}
    if "FrontierResearch.BetaEta.classification" not in expected:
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
        checked, axioms = {}, set()
        for line in rows.splitlines():
            if line.startswith("CHECK "):
                _, name, *rest = line.split()
                checked[name] = set(rest[0].split(",")) if rest else set()
                axioms.update(checked[name])
        errors = {name for name, deps in expected.items() if checked.get(name) != deps}
        if errors or axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"Coverage or axiom failure: {errors}, {axioms}")
        print(f"Compiled and audited {len(expected)} theorems. Replaying Variant.", file=sys.stderr)
        subprocess.run([str(bindir / "leanchecker"), "--fresh", "Variant"],
                       cwd=base, env=env, check=True, timeout=1200)
    print(json.dumps(dict(status="PASS", summary="Variant compiled, audited and replayed",
                          lean=version, imports=modules, source_theorems=len(expected),
                          axioms=sorted(axioms), threads=2,
                          source_sha256=hashlib.sha256(lean_source.encode()).hexdigest()),
                     sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except subprocess.TimeoutExpired as error:
        print(json.dumps(dict(status="UNKNOWN", summary=f"{Path(error.cmd[0]).name} timed out")))
        raise SystemExit(2)
