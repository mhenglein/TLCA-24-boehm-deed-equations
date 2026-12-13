#!/usr/bin/env python3
"""Check declaration links, and optionally rebuild the paper and compare the PDF."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper/tlca24.tex"
PDF = ROOT / "output/pdf/tlca24.pdf"
BASE = "https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/"


def check_lean_link(path: Path, fragment: str, label: str) -> None:
    """Check a local Markdown link to a Lean declaration."""
    anchor = re.fullmatch(r"L([1-9]\d*)", fragment)
    lines = path.read_text().splitlines()
    decl = re.compile(r"^(?:@\[.*?\] )?(?:noncomputable )?"
                      r"(?:theorem|def|inductive|abbrev|structure|class|instance) ([\w.]+)")
    index = int(anchor[1]) - 1 if anchor else len(lines)
    target = decl.match(lines[index]) if index < len(lines) else None
    if not target:
        raise ValueError(f"Expected a Lean declaration at {path}#{fragment}")
    # Descriptive labels are allowed. Match an explicit declaration name exactly.
    name = label.strip("`").split(".")[-1]
    if name != target[1].split(".")[-1] and any(
            m[1].split(".")[-1] == name for line in lines if (m := decl.match(line))):
        raise ValueError(f"Wrong target for {label} at {path}#{fragment}")


def check_source(tex: str, *, pinned: bool = False) -> set[str]:
    match = re.search(re.escape(BASE) + r"([a-f0-9]{40})/formal/FrontierResearch/#1", tex)
    if not match:
        raise ValueError("Missing pinned source in Lean link macro")
    sha = match[1]
    refs = re.findall(r"\\lean\{(\w+)\}\{([\w.\\]+)\}\{(\d+)\}", tex)
    if not refs or len(refs) != tex.count(r"\lean{"):
        raise ValueError("Malformed or missing theorem link")
    targets = set()
    checked = set()
    for module, label, line in refs:
        path = f"formal/FrontierResearch/{module}.lean"
        data = (ROOT / path).read_bytes()
        if pinned and path not in checked:
            if data != subprocess.check_output(["git", "show", f"{sha}:{path}"], cwd=ROOT):
                raise ValueError(f"Proof differs from paper pin: {path}")
            checked.add(path)
        lines = data.decode().splitlines()
        name = label.replace(r"\_", "_")
        if not (0 < int(line) <= len(lines) and re.match(
                rf"(?:@\[\w+\] )?theorem {re.escape(name)}\b", lines[int(line) - 1])):
            raise ValueError(f"Wrong target for {label} at {path}:{line}")
        targets.add(f"{BASE}{sha}/{path}#L{line}")
    return targets


def extract(pdf: Path) -> tuple[bytes, set[str]]:
    text = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"])
    urls = subprocess.check_output(["pdfinfo", "-url", str(pdf)], text=True)
    links = {line.split()[-1] for line in urls.splitlines() if "Annotation" in line}
    return text, links


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="requires Tectonic and Poppler")
    parser.add_argument("--pinned", action="store_true", help="requires the cited commit locally")
    args = parser.parse_args()
    tex = TEX.read_text()
    targets = check_source(tex, pinned=args.pinned)
    print(f"Source links: PASS ({len(targets)} distinct Lean declarations)")
    if args.rebuild:
        with tempfile.TemporaryDirectory(prefix="TLCA-24-paper-") as out:
            build = subprocess.run(["tectonic", "--outdir", out, str(TEX)], cwd=ROOT, check=True,
                                   text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if "Overfull" in build.stdout or "Underfull" in build.stdout:
                raise SystemExit(build.stdout)
            text, links = extract(PDF)
            if (text, links) != extract(Path(out) / PDF.name):
                raise SystemExit("Rebuilt PDF text or links differ")
            sources = {u for u in re.findall(r"\\href\{(https://[^}]+)\}", tex) if "#1" not in u}
            if links != targets | sources:
                raise SystemExit(f"PDF links differ: {links ^ (targets | sources)}")
            print(f"PDF: PASS ({text.count(bytes([12]))} pages, {len(links)} distinct links)")


if __name__ == "__main__":
    main()
