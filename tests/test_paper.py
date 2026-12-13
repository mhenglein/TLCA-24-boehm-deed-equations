from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from scripts.check_paper import PACKAGE, PAPERS, TEX, check_lean_link, check_source, source_package


class PaperTests(unittest.TestCase):
    def test_linked_theorems(self):
        links = check_source(TEX.read_text())
        self.assertTrue(any("Universal.lean" in link for link in links))

    def test_rejects_wrong_declaration(self):
        broken = TEX.read_text().replace(r"\lean{Universal}{equation}", r"\lean{Universal}{universal}")
        with self.assertRaisesRegex(ValueError, "Wrong target"):
            check_source(broken)

    def test_marked_proof_pin(self):
        tex = TEX.read_text()
        links = check_source(tex)
        self.assertTrue(any("/FiniteMember/Answer.lean" in url for url in links))
        altered = tex.replace(r"\markedlean{Answer}{twoProbes}", r"\markedlean{Answer}{binary}")
        with self.assertRaisesRegex(ValueError, "Wrong target"):
            check_source(altered)
        with self.assertRaisesRegex(ValueError, "missing theorem link"):
            check_source(tex.replace(r"\newcommand{\markedlean}", r"\newcommand{\unknown}"))

    def test_deed_proof_pin(self):
        tex = TEX.read_text()
        links = check_source(tex)
        self.assertTrue(any(url.endswith("/DeedProbe/Answer.lean#L38") for url in links))
        ref = r"\deedlean{Answer}{answer}{38}"
        with self.assertRaisesRegex(ValueError, "Wrong target"):
            check_source(tex.replace(ref, r"\deedlean{Answer}{twoDeeds}{38}"))
        with self.assertRaisesRegex(ValueError, "missing theorem link"):
            check_source(tex.replace(ref, r"\deedlean{Answer}{answer}{?}"))

    def test_standalone_sources(self):
        self.assertEqual(set(PAPERS), set(TEX.parent.glob("*.tex")))
        self.assertEqual(PACKAGE.read_bytes(), source_package())
        with ZipFile(BytesIO(PACKAGE.read_bytes())) as archive:
            for paper in PAPERS:
                self.assertEqual(archive.read(paper.name), paper.read_bytes())
                source = paper.read_text()
                self.assertIn(r"\documentclass[11pt,a4paper]{article}", source)
                self.assertIn(r"\begin{abstract}", source)
                self.assertIn(r"\begin{thebibliography}", source)
                self.assertNotRegex(source, r"\\(?:newpage|clearpage|pagebreak)\b|fancyhdr")

    def test_historical_links(self):
        deeds, relation = (check_source(p.read_text(), historical=True) for p in PAPERS[1:])
        self.assertTrue(any("/FrontierResearch.lean#L" in url for url in deeds))
        self.assertTrue(any("/FrontierResearch/Rows.lean#L" in url for url in relation))

    def test_local_lean_links(self):
        with TemporaryDirectory(prefix="TLCA-24-links-") as tmp:
            source = Path(tmp) / "Test.lean"
            source.write_text("def exampleOne := 1\n\ntheorem exampleTwo : True := trivial\n")
            check_lean_link(source, "L1", "Example definition")
            check_lean_link(source, "L3", "Test.exampleTwo")
            with self.assertRaisesRegex(ValueError, "Wrong target"):
                check_lean_link(source, "L1", "Test.exampleTwo")
            for target in ("L0", "L2", "L99999"):
                with self.assertRaisesRegex(ValueError, "Expected a Lean declaration"):
                    check_lean_link(source, target, "Proof")
