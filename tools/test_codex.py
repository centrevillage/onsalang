#!/usr/bin/env python3
"""Self-tests of tools/codex.py with a local stand-in for codex exec."""
import json
import os
import sys
import tempfile
import unittest
from contextlib import chdir
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import codex  # noqa: E402
import repo  # noqa: E402
from selftest_support import git_in, quiet_out  # noqa: E402

SYNC = """\
import os, sys
from pathlib import Path
assert sys.argv[1:] == ["sync"]
assert Path.cwd() == Path(__file__).resolve().parents[1]
Path(os.environ["MARK"]).touch()
sys.exit(int(os.environ["CONFLICT"]))
"""

FAKE = """\
import json, os, sys
from pathlib import Path
args = sys.argv[1:]
tree = Path(args[args.index("-C") + 1])
out = Path(args[args.index("--add-dir") + 1])
assert Path(os.environ["MARK"]).exists() and (out / "tmp").is_dir()
assert not (out / "final.md").exists()
(out / "args").write_text(json.dumps(args))
(out / "stdin").write_text(sys.stdin.read())
Path(args[args.index("-o") + 1]).write_text("done")
print("log", file=sys.stderr)
print('{"type":"thread.started","thread_id":"abc"}')
print('{"type":"turn.started"}')
print('warning: not json')
print('{"foo":1}')
print('{"type":"turn.completed","usage":{"input_tokens":99}}')
for i in (1, 2):
    print(json.dumps(dict(type="turn.completed", usage=dict(
        input_tokens=10*i, cached_input_tokens=4*i, output_tokens=i))))
if os.environ["CHANGE"]:
    (tree / "new").write_text("new")
sys.exit(int(os.environ["CODE"]))
"""


class Codex(unittest.TestCase):
    def test_help(self):
        self.assertEqual(set(codex.COMMANDS), {"run", "usage"})
        for name, c in codex.COMMANDS.items():
            self.assertEqual(c.roles, ("parent",))
            self.assertIn("parent", repo.ROLES)
            code, lines = quiet_out(codex.main, ["help", name])
            self.assertEqual(code, 0)
            for part in (c.purpose, c.when, c.example):
                self.assertTrue(part)
                self.assertIn(part, "\n".join(lines))

    def test_run(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d).resolve()
            main, out, ticket = root / "main", root / "out dir", root / "ticket.md"
            tree = main / ".claude/worktrees/unit"
            (main / "tools").mkdir(parents=True)
            (main / "tools/work.py").write_text(SYNC)
            agents = main / ".claude/agents"
            agents.mkdir(parents=True)
            for role in ("impl", "test"):
                (agents / f"onsa-{role}.md").touch()
            git_in(main, "init", "-q", "-b", "dev")
            for key, value in (("user.name", "t"), ("user.email", "t@t"), ("commit.gpgsign", "false")):
                git_in(main, "config", key, value)
            git_in(main, "add", "tools", ".claude/agents")
            git_in(main, "commit", "-qm", "base")
            git_in(main, "worktree", "add", "-qb", "unit", str(tree))
            fake = root / "codex"
            fake.write_text(f"#!{sys.executable}\n" + FAKE)
            fake.chmod(0o755)
            ticket.write_text("# 票\n{body}\n")
            env = dict(PATH=f"{root}{os.pathsep}{os.environ['PATH']}", MARK=str(root / "sync"),
                       CONFLICT="1", CODE="0", CHANGE="")
            args = ["run", str(tree), str(ticket), "--out", str(out)]
            with chdir(main), mock.patch.dict(os.environ, env), mock.patch.object(repo, "ROOT", main):
                for invalid in (args[:-1] + [str(tree / "out")], args + ["--role", "foo"],
                                args[:2] + [str(root / "missing")] + args[3:]):
                    code, lines = quiet_out(codex.main, invalid)
                    self.assertEqual((code, len(lines)), (1, 1))
                    self.assertFalse((root / "sync").exists())
                self.assertEqual(quiet_out(codex.main, args)[0], 1)
                self.assertTrue((root / "sync").exists())
                self.assertFalse((out / "args").exists())
                (root / "sync").unlink()
                os.environ["CONFLICT"] = "0"
                code, lines = quiet_out(codex.main, args)
                self.assertEqual(code, 0, lines)
                self.assertEqual(git_in(tree, "log", "-1", "--format=%s"), "base\n")
                self.assertIn("onsa-impl", (out / "stdin").read_text())
                self.assertIn("model_reasoning_effort=high", json.loads((out / "args").read_text()))

                args[1] = "unit"
                os.environ.update(CHANGE="yes", CODE="7")
                code, lines = quiet_out(codex.main, args + ["--role", "test", "--effort", "medium"])
                self.assertEqual(code, 7, lines)
                self.assertEqual(git_in(tree, "log", "--format=%s"), "WIP: codex unit\nbase\n")
                self.assertEqual(git_in(tree, "status", "--porcelain"), "")
                self.assertEqual(git_in(tree, "show", "HEAD:new"), "new")
            self.assertEqual(json.loads((out / "args").read_text()), [
                "exec", "-C", str(tree), "-s", "workspace-write", "--add-dir", str(out),
                "-c", "model_reasoning_effort=medium", "-o", str(out / "final.md"), "--json", "-"])
            full = (out / "ticket_full.md").read_text()
            self.assertEqual((out / "stdin").read_text(), full)
            self.assertTrue(full.startswith("## 始めに（あなたの定義）"))
            for part in (f"{tree}/.claude/agents/onsa-test.md", f"{tree}/rules/README.md",
                         f"{tree}/tools/guard.py", f"TMPDIR={out}/tmp", "git は読むだけ",
                         "決めた範囲の最小の形で作る。", "cargo は作業ツリーの中でビルドしてよく、テストは絞って回す。"):
                self.assertIn(part, full)
            self.assertTrue(full.endswith("\n\n" + ticket.read_text()))
            self.assertEqual((out / "final.md").read_text(), "done")
            self.assertEqual((out / "stderr.txt").read_text(), "log\n")
            run = json.loads((out / "run.json").read_text())
            self.assertEqual(run["exit"], 7)
            self.assertGreaterEqual(run["end"], run["start"])
            usage = ["usage", str(out)]
            self.assertEqual(quiet_out(codex.main, usage), (0, [lines[-1]]))
            summary = "thread abc input 30 cached 12 output 3"
            (out / "run.json").write_text(json.dumps(dict(start=10, end=100, exit=7)))
            self.assertEqual(quiet_out(codex.main, usage), (0, [summary + " 1.5 min"]))
            (out / "run.json").unlink()
            self.assertEqual(quiet_out(codex.main, usage), (0, [summary]))


if __name__ == "__main__":
    unittest.main()
