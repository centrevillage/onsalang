#!/usr/bin/env python3
"""Run a ticket with Codex and read its token usage."""
import json
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import guard  # noqa: E402
import repo  # noqa: E402
import work  # noqa: E402

PREAMBLE = """## 始めに（あなたの定義）

- あなたは Onsa の開発の担当 `onsa-{role}` です。まず `{agent}` を読み、本文を自分の定義として従ってください（frontmatter は別の道具のためのもので無視してよい）。定義の「共通の規則」のとおり `{tree}/rules/README.md` を読み、自分の役割の行のファイルを読む。
- 規則の文の Claude Code に固有の言葉（Agent、SendMessage、フック、`handback/`、scratchpad、作業ツリーの `work.py sync`）はあなたに当たらない。`work.py sync` は回さない。git は読むだけ（コミット・`stash`・`checkout`・`reset`・`merge` をしない）。親が差分を写してコミットする。
- gate は回さない（親が回す）。`onsa`・`onsa_cases`・`cargo test` の重い処理は `python3 -B {tree}/tools/guard.py run <GB> <秒> -- <命令>` で包む。並列は 4 まで。
- cargo は作業ツリーの中でビルドしてよく、テストは絞って回す。
- 決めた範囲の最小の形で作る。票に無い旗・出力・一般化・既にある所の作り替えを足さない。要ると思ったら作らずに報告の問いに。
- 台本・出力・一時のファイルは `{out}` の下に置く（一時ファイルは `TMPDIR={out}/tmp`）。報告の名前のファイルは書かない。報告は最後の返答の本文に日本語で。

"""


LOOK = """## 始めに（あなたの役割: look）
- あなたは `{root}` のリポジトリの読むだけの調べの担当です。`{root}/rules/README.md` があれば読む。
- リポジトリのファイルを変えない。git は読むだけ（コミット・`stash`・`checkout`・`reset`・`merge` をしない）。`tools/web.py`・`tools/gate.sh`・`cargo` の検査を回さない。重い処理は `python3 -B {onsa}/tools/guard.py run <GB> <秒> -- <命令>` で包む。
- 台本・出力・一時のファイルは `{out}` の下だけに置く（一時ファイルは `TMPDIR={out}/tmp`）。報告の名前のファイルは書かない。報告は最後の返答の本文に日本語で。

"""

EDIT = """## 始めに（あなたの役割: edit）
- あなたは `{repo}` のリポジトリの実装の担当です。始めにリポジトリの README と、あれば CONTRIBUTING・開発の手引きを読む。
- git は読むだけ（コミット・`stash`・`checkout`・`reset`・`merge` をしない）。親が差分を読んでコミットする。重い処理は `python3 -B {onsa}/tools/guard.py run <GB> <秒> -- <命令>` で包む。
- 決めた範囲の最小の形で作る。票に無い旗・出力・一般化を足さない。
- 台本・出力・一時のファイルは `{out}` の下に置く（一時ファイルは `TMPDIR={out}/tmp`）。報告の名前のファイルは書かない。報告は最後の返答の本文に日本語で。

"""


def usage(args):
    thread = "-"
    inputs = cached = outputs = 0
    with (args.out / "events.jsonl").open("rb") as events:
        for line in events:
            try:
                event = json.loads(line)
            except ValueError:
                continue
            if not isinstance(event, dict):
                continue
            if event.get("type") == "thread.started" and isinstance(event.get("thread_id"), str):
                thread = event["thread_id"]
            elif event.get("type") == "turn.completed" and isinstance(event.get("usage"), dict):
                tokens = event["usage"]
                inp, hit, out = tokens.get("input_tokens"), tokens.get("cached_input_tokens"), tokens.get("output_tokens")
                if not all(type(n) is int for n in (inp, hit, out)):
                    continue
                inputs += inp
                cached += hit
                outputs += out
    duration = ""
    record = args.out / "run.json"
    if record.exists():
        times = json.loads(record.read_text(encoding="utf-8"))
        duration = f" {(times['end'] - times['start']) / 60:.1f} min"
    print(f"thread {thread} input {inputs} cached {cached} output {outputs}{duration}")
    return 0


def run(args):
    tree = work.worktree_of(repo.ROOT, args.worktree).resolve()
    out = args.out
    if out.is_relative_to(tree):
        raise ValueError(f"--out is inside the worktree: {out}")
    agent = tree / f".claude/agents/onsa-{args.role}.md"
    if not agent.is_file():
        raise ValueError(f"missing role definition: {agent}")
    return execute(args, tree, PREAMBLE.format(role=args.role, agent=agent, tree=tree, out=out))


def look(args):
    main = work.main_of(repo.ROOT)
    root = args.root.resolve() if args.root else main
    if not root.is_dir():
        raise ValueError(f"--root is not a directory: {root}")
    return execute(args, args.out, LOOK.format(root=root, onsa=main, out=args.out))


def inside(path, tree):
    # The tail of --out need not exist yet.
    return any(p.exists() and p.samefile(tree) for p in (path, *path.parents))


def edit(args):
    main = work.main_of(repo.ROOT)
    tree = args.repo.resolve()
    if any(inside(tree, p) or inside(p, tree) for p in (main, repo.ROOT)):
        raise ValueError(f"overlaps Onsa: {tree}, use run")
    other = repo.main_tree(tree)
    if other and other.samefile(main):
        raise ValueError(f"Onsa worktree: {tree}, use run")
    if inside(args.out, tree):
        raise ValueError(f"--out is inside the repository: {args.out}")
    return execute(args, tree, EDIT.format(repo=tree, onsa=main, out=args.out))


def execute(args, tree, intro):
    out = args.out
    body = args.ticket.read_text(encoding="utf-8")
    if args.cmd == "run" and subprocess.run([sys.executable, "-B", tree / "tools/work.py", "sync"], cwd=tree).returncode:
        return 1
    (out / "tmp").mkdir(parents=True, exist_ok=True)
    ticket = out / "ticket_full.md"
    ticket.write_text(intro + body, encoding="utf-8")
    final = out / "final.md"
    final.unlink(missing_ok=True)
    add = ["--skip-git-repo-check"] if args.cmd == "look" else ["--add-dir", out]
    command = ["codex", "exec", "-C", tree, "-s", "workspace-write", *add,
               "-c", f"model_reasoning_effort={args.effort}", "-o", final, "--json", "-"]
    with ticket.open("rb") as src, (out / "events.jsonl").open("wb") as events, (out / "stderr.txt").open("wb") as err:
        start = time.time()
        code = subprocess.run(command, stdin=src, stdout=events, stderr=err).returncode
        record = dict(start=start, end=time.time(), exit=code)
    (out / "run.json").write_text(json.dumps(record) + "\n", encoding="utf-8")
    if args.cmd == "run" and work.uncommitted(tree):
        work.wip(tree, f"WIP: codex {tree.name}")
    usage(args)
    return guard.exit_code(code)


def ticket_args(p):
    p.add_argument("ticket", type=Path, help="前置きを付ける票のファイル")
    p.add_argument("--out", required=True, type=lambda s: Path(s).resolve(),
                   help="票と実行記録、報告 final.md を置くディレクトリ")
    p.add_argument("--effort", default="high", help="推論の努力（既定 high）")


def run_args(p):
    p.add_argument("worktree", help=".claude/worktrees/ の下の名前か作業ツリーの経路")
    ticket_args(p)
    p.add_argument("--role", default="impl", help="onsa- に続く役割の名（既定 impl）")


def look_args(p):
    ticket_args(p)
    p.add_argument("--root", type=Path, help="読むリポジトリ（既定は Onsa の主のツリー）")


def edit_args(p):
    p.add_argument("repo", type=Path, help="Onsa の外のリポジトリ")
    ticket_args(p)


def usage_args(p):
    p.add_argument("out", type=Path, help="run・look・edit の --out に渡したディレクトリ")


C = repo.Command
COMMANDS = {
    "run": C(run_args, run, ("parent",),
             "作業ツリーに dev を取り込み、前置きを付けた票で Codex を回し、変更を WIP にまとめる",
             "親が担当に票を渡すとき。同期で衝突したらそこで止まる。終了後は final.md で報告を読む",
             "codex.py run x1 /tmp/x1/ticket.md --out /tmp/x1"),
    "look": C(look_args, look, ("parent",),
              "出力先で Codex を回し、指定したリポジトリを読むだけの調べを頼む",
              "親が同期や WIP のコミットをせずに調べを頼むとき。報告は final.md で読む",
              "codex.py look /tmp/x1/ticket.md --out /tmp/x1"),
    "edit": C(edit_args, edit, ("parent",),
              "Onsa の外のリポジトリで Codex に実装を頼む",
              "親が別のリポジトリの差分を読んでコミットするとき。同期と WIP のコミットはしない",
              "codex.py edit ~/projects/onsa-vscode /tmp/x1/ticket.md --out /tmp/x1"),
    "usage": C(usage_args, usage, ("parent",),
               "スレッド ID、入力（うちキャッシュ）、出力のトークン数と、run.json があれば時間（分）を出す",
               "親が実行後に events.jsonl の全ターンの使用量を確かめるとき",
               "codex.py usage /tmp/x1"),
}  # fmt: skip


def main(argv=None):
    args = repo.parse_command("codex.py", __doc__, COMMANDS, argv)
    try:
        return args.run_(args)
    except (work.Failed, OSError, ValueError, KeyError) as error:
        print(f"codex.py: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
