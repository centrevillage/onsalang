"""Self-test of the web checks' command line."""
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import web  # noqa: E402


class Web(unittest.TestCase):
    def test_help(self):
        with mock.patch.object(web.subprocess, "Popen") as start, mock.patch.object(sys, "stdout", io.StringIO()) as out:
            with self.assertRaises(SystemExit) as stop:
                web.main(["--help"])
            self.assertEqual(stop.exception.code, 0)
            start.assert_not_called()
            for part in ("cargo web", "Node", "Chrome", "約 1 分"):
                self.assertIn(part, out.getvalue())


if __name__ == "__main__":
    unittest.main()
