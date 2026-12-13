from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts.check_paper import TEX, check_lean_link, check_source


class PaperTests(unittest.TestCase):
    def test_linked_theorems(self):
        links = check_source(TEX.read_text())
        self.assertTrue(any("Universal.lean" in link for link in links))

    def test_rejects_wrong_declaration(self):
        broken = TEX.read_text().replace(r"\lean{Universal}{equation}", r"\lean{Universal}{universal}")
        with self.assertRaisesRegex(ValueError, "Wrong target"):
            check_source(broken)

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
