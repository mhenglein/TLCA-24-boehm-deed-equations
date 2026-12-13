#!/usr/bin/env python3
"""Check the manuscript sources and optionally build or verify the distributed editions."""
from __future__ import annotations

import argparse
import hashlib
from io import BytesIO
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper/tlca24.tex"
OUTPUT = ROOT / "output/pdf"
PACKAGE = ROOT / "output/latex/tlca24-source.zip"
PAPERS = (TEX, ROOT / "paper/deeds.tex", ROOT / "paper/whole-relation.tex")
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


def check_source(tex: str, *, pinned: bool = False, historical: bool = False) -> set[str]:
    """Check current links locally and, with a full clone, all links at their own pins."""
    # New results can cite their own proof revision without changing earlier links.
    macros = re.findall(r"\\newcommand\{\\(lean|markedlean)\}\[3\]\{\\href\{" + re.escape(BASE)
                        + r"([a-f0-9]{40})/formal/FrontierResearch((?:/\w+)*/?)#1\.lean\\#L#3\}", tex)
    pins = {key: (sha, prefix) for key, sha, prefix in macros}
    if "lean" not in pins or len(pins) != len(macros):
        raise ValueError("Missing or duplicate pinned source in Lean link macro")
    refs = re.findall(r"\\(lean|markedlean)\{(/?\w*)\}\{([\w.\\]+)\}\{(\d+)\}", tex)
    if (not refs or {ref[0] for ref in refs} != pins.keys()
            or len(refs) != tex.count(r"\lean{") + tex.count(r"\markedlean{")):
        raise ValueError("Malformed or missing theorem link")
    targets = set()
    checked = {}
    for key, module, label, line in refs:
        sha, prefix = pins[key]
        suffix = prefix + module
        if suffix and not re.fullmatch(r"(?:/\w+)+", suffix):
            raise ValueError(f"Invalid Lean path: {suffix}")
        path = f"formal/FrontierResearch{suffix}.lean"
        targets.add(f"{BASE}{sha}/{path}#L{line}")
        if historical and not pinned:
            continue  # A shallow clone may lack the earlier proofs.
        if (sha, path) not in checked:
            if pinned:
                data = subprocess.check_output(["git", "show", f"{sha}:{path}"], cwd=ROOT)
                if not historical and data != (ROOT / path).read_bytes():
                    raise ValueError(f"Proof differs from paper pin: {path}")
            else:
                data = (ROOT / path).read_bytes()
            checked[sha, path] = data.decode().splitlines()
        lines = checked[sha, path]
        name = label.replace(r"\_", "_")
        if not (0 < int(line) <= len(lines) and re.match(
                rf"(?:@\[\w+\] )?theorem {re.escape(name)}\b", lines[int(line) - 1])):
            raise ValueError(f"Wrong target for {label} at {path}:{line}")
    return targets


def source_package() -> bytes:
    """Each paper includes its bibliography and uses only standard TeX packages."""
    files = {p.name: p.read_bytes() for p in PAPERS}
    guide = ("TLCA 24. Sharp recovery and loss in deed equations\n\n"
             "tlca24.tex is the main paper. The other two are historical companions.\n"
             "Build any one independently with Tectonic 0.17.0 in this directory.\n"
             "The first run may download standard TeX packages.\n\n")
    guide += "".join(f"tectonic {name}\n" for name in files)
    files["BUILD.txt"] = (guide + "\n" + BASE.split("/blob/")[0] + "\n").encode()
    data = BytesIO()
    with ZipFile(data, "w") as archive:
        for name, contents in files.items():
            info = ZipInfo(name)  # fixed timestamp, uncompressed for deterministic bytes
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, contents)
    return data.getvalue()


def extract(pdf: Path) -> tuple[bytes, set[str]]:
    text = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"])
    urls = subprocess.check_output(["pdfinfo", "-url", str(pdf)], text=True)
    links = {line.split()[-1] for line in urls.splitlines() if "Annotation" in line}
    return text, links


def render_digest(pdf: Path) -> bytes:
    """Compare the visible pages without depending on PDF timestamps or object numbers."""
    with tempfile.TemporaryFile() as pages:
        subprocess.run(["pdftoppm", "-scale-to", "900", str(pdf)],
                       stdout=pages, check=True, timeout=120)
        if not pages.tell():
            raise ValueError(f"No rendered pages for {pdf.name}")
        pages.seek(0)
        return hashlib.file_digest(pages, "sha256").digest()


def compile_paper(folder: Path, name: str) -> Path:
    build = subprocess.run(["tectonic", "--keep-logs", name], cwd=folder,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=180)
    if build.returncode:
        raise SystemExit(build.stdout)
    log = (folder / name).with_suffix(".log").read_text()
    problems = re.findall(r"^.*(?:Overfull |Underfull |Missing character:|"
                          r"LaTeX Warning:|Package \S+ Warning:|Font Warning:).*$", log, re.M)
    if problems:
        raise SystemExit(f"{name}\n" + "\n".join(problems))
    return (folder / name).with_suffix(".pdf")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", action="store_true", help="publish local PDFs and source ZIP")
    mode.add_argument("--rebuild", action="store_true", help="verify all PDFs from the source ZIP")
    parser.add_argument("--pinned", action="store_true", help="check all proof pins in a full clone")
    args = parser.parse_args()
    package = source_package()
    if not args.build and PACKAGE.read_bytes() != package:
        raise SystemExit("The source ZIP is stale. Run python3 scripts/check_paper.py --build")
    with tempfile.TemporaryDirectory(prefix="TLCA-24-paper-") as out:
        temp = Path(out)
        with ZipFile(BytesIO(package)) as archive:
            archive.extractall(temp)
        for source in PAPERS:
            tex = (temp / source.name).read_text()
            historical = source != TEX
            targets = check_source(tex, pinned=args.pinned, historical=historical)
            status = "historical lines not checked" if historical and not args.pinned else "lines verified"
            print(f"{source.name}: {len(targets)} distinct Lean links ({status})")
            if not (args.build or args.rebuild):
                continue
            pdf = compile_paper(temp, source.name)
            text, links = extract(pdf)
            if args.rebuild and (text, links) != extract(OUTPUT / pdf.name):
                raise SystemExit(f"{pdf.name}: rebuilt text or links differ")
            if args.rebuild and render_digest(pdf) != render_digest(OUTPUT / pdf.name):
                raise SystemExit(f"{pdf.name}: rendered pages differ")
            sources = {u.replace(r"\#", "#") for u in re.findall(r"\\href\{(https://[^}]+)\}", tex) if "#1" not in u}
            if links != targets | sources:
                raise SystemExit(f"{pdf.name}: PDF links differ: {links ^ (targets | sources)}")
            print(f"{pdf.name}: PASS ({text.count(bytes([12]))} pages, {len(links)} distinct links)")
        if args.build:
            PACKAGE.parent.mkdir(parents=True, exist_ok=True)
            PACKAGE.write_bytes(package)
            for source in PAPERS:
                pdf = (temp / source.name).with_suffix(".pdf")
                (OUTPUT / pdf.name).write_bytes(pdf.read_bytes())


if __name__ == "__main__":
    main()
