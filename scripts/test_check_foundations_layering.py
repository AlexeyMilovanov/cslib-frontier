"""Unit tests for scripts/check_foundations_layering.py."""

from __future__ import annotations

import contextlib
import io
import pathlib
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_foundations_layering as cfl  # noqa: E402


class FoundationsLayeringTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="foundations-layering-")
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/Foundations/Legacy.lean",
            "module\n"
            "public import CslibFrontier.Init\n"
            "public import CslibFrontier.Probability.PMF\n"
            "import CslibFrontier.Tactic.Basic\n"
            "theorem legacy : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Probability/PMF.lean",
            "module\n"
            "public import CslibFrontier.Init\n"
            "theorem pmf_ok : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Probability/Helper.lean",
            "module\n"
            "public import CslibFrontier.Probability.PMF\n"
            "theorem helper : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base_sha = self.git("rev-parse", "HEAD").strip()

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def write(self, rel: str, text: str) -> pathlib.Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def run_main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = cfl.main(["--root", str(self.root), *args])
        return code, out.getvalue(), err.getvalue()

    def test_unchanged_and_existing_edge_preserved(self) -> None:
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

        # Downgrading visibility of an existing reverse import and adding allowed imports passes.
        self.write(
            "CslibFrontier/Foundations/Legacy.lean",
            "module\n"
            "public import CslibFrontier.Init\n"
            "public import CslibFrontier.Foundations.Other\n"
            "import CslibFrontier.Probability.PMF\n"
            "import CslibFrontier.Tactic.Extra\n"
            "import Mathlib.Data.Nat.Basic\n"
            "theorem legacy : True := trivial\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

    def test_removing_edge_passes_and_readding_after_commit_fails(self) -> None:
        self.write(
            "CslibFrontier/Foundations/Legacy.lean",
            "module\npublic import CslibFrontier.Init\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

        self.git("add", ".")
        self.git("commit", "-qm", "remove edge")
        new_base = self.git("rev-parse", "HEAD").strip()

        self.write(
            "CslibFrontier/Foundations/Legacy.lean",
            "module\npublic import CslibFrontier.Probability.PMF\n",
        )
        code, _, err = self.run_main("--base", new_base)
        self.assertEqual(code, 1)
        self.assertIn("CslibFrontier.Probability.PMF", err)

    def test_new_downstream_import_in_added_and_modified_files_fails(self) -> None:
        self.assertEqual(cfl.ALLOWED_PREFIXES, {"Foundations", "Init", "Tactic"})
        for domain in (
            "Algorithms", "Computability", "Crypto", "DataStructure", "GameTheory",
            "Languages", "Logics", "MachineLearning", "Privacy", "Probability",
            "Systems", "FutureDomain",
        ):
            with self.subTest(domain=domain):
                path = self.write(
                    "CslibFrontier/Foundations/New.lean",
                    f"module\nimport CslibFrontier.{domain}.Foo\n",
                )
                code, _, err = self.run_main("--base", self.base_sha)
                self.assertEqual(code, 1)
                self.assertIn("CslibFrontier/Foundations/New.lean:2:", err)
                self.assertIn(f"CslibFrontier.{domain}.Foo", err)
                path.unlink()

        self.write(
            "CslibFrontier/Foundations/Legacy.lean",
            "module\n"
            "public import CslibFrontier.Probability.PMF\n"
            "meta import CslibFrontier.Computability.Circuit.Basic\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("CslibFrontier.Computability.Circuit.Basic", err)
        self.assertNotIn("CslibFrontier.Probability.PMF", err)

    def test_rename_within_foundations_keeps_prior_edges(self) -> None:
        self.git(
            "mv",
            "CslibFrontier/Foundations/Legacy.lean",
            "CslibFrontier/Foundations/Renamed.lean",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

        # Adding a second downstream import during the rename is still rejected.
        renamed = self.root / "CslibFrontier/Foundations/Renamed.lean"
        renamed.write_text(
            renamed.read_text(encoding="utf-8").replace(
                "import CslibFrontier.Tactic.Basic\n",
                "import CslibFrontier.Crypto.Game.Basic\n",
            ),
            encoding="utf-8",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("CslibFrontier.Crypto.Game.Basic", err)

    def test_downstream_module_rename_preserved_only_for_existing_importer(self) -> None:
        self.git(
            "mv",
            "CslibFrontier/Probability/PMF.lean",
            "CslibFrontier/Probability/PMFCore.lean",
        )
        legacy = self.root / "CslibFrontier/Foundations/Legacy.lean"
        legacy.write_text(
            legacy.read_text(encoding="utf-8").replace(
                "CslibFrontier.Probability.PMF",
                "CslibFrontier.Probability.PMFCore",
            ),
            encoding="utf-8",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

        # A separate file that did not import PMF still cannot add PMFCore.
        self.write(
            "CslibFrontier/Foundations/Other.lean",
            "module\nimport CslibFrontier.Probability.PMFCore\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("CslibFrontier/Foundations/Other.lean:2:", err)

    def test_symlink_is_skipped_in_ratchet(self) -> None:
        link = self.root / "CslibFrontier/Foundations/Link.lean"
        link.symlink_to(self.root / "CslibFrontier/Probability/Helper.lean")
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

    def test_moving_downstream_file_into_foundations_fails(self) -> None:
        self.git(
            "mv",
            "CslibFrontier/Probability/Helper.lean",
            "CslibFrontier/Foundations/Helper.lean",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("CslibFrontier/Foundations/Helper.lean:2:", err)
        self.assertIn("CslibFrontier.Probability.PMF", err)

    def test_report_summarizes_existing_edges(self) -> None:
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 reverse import(s) across 1 file(s) (Probability: 1).", out)

    def test_commented_import_is_ignored_and_ambiguous_header_fails(self) -> None:
        self.write(
            "CslibFrontier/Foundations/Commented.lean",
            "module\n-- import CslibFrontier.Crypto.Foo\ntheorem ok : True := trivial\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

        self.write(
            "CslibFrontier/Foundations/Broken.lean",
            "/- unterminated comment\nimport CslibFrontier.Crypto.Foo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("cannot parse module header", err)


if __name__ == "__main__":
    unittest.main()
