import unittest
from scripts.check_paper import TEX, check_source


class PaperTests(unittest.TestCase):
    def test_linked_theorems(self):
        links = check_source(TEX.read_text())
        self.assertTrue(any("Universal.lean" in link for link in links))

    def test_rejects_wrong_declaration(self):
        broken = TEX.read_text().replace(r"\lean{Universal}{equation}", r"\lean{Universal}{universal}")
        with self.assertRaisesRegex(ValueError, "Wrong target"):
            check_source(broken)
