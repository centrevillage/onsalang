#!/usr/bin/env python3
"""The hooks of Claude Code (X-9, X9-42 to X9-61): one tool, one subcommand per event.

    python3 -B tools/hooks/claude_hook.py PreToolUse | PostToolUse | SessionStart | SubagentStop  < the hook's JSON
    python3 -B tools/hooks/claude_hook.py WorktreeCreate | WorktreeRemove  < the hook's JSON
    python3 -B tools/hooks/claude_hook.py help [--role ROLE] [EVENT]

The settings (`.claude/settings.json`, the user's) run each event's command; the hook's JSON comes on stdin, and
what Claude Code reads (https://code.claude.com/docs/en/hooks) goes to stdout as one JSON object, or nothing.
The role is `agent_type` looked up in `repo.ROLES` (no `agent_type`: the main session, the parent).
Only a stop prints `permissionDecision` (`deny`); the other outputs leave the permission to the rules.
The exit is 0 but for WorktreeCreate and WorktreeRemove: an error does nothing for that event and writes one line
to `<scratchpad_dir>/hooks/errors.log` (stderr when the input has no `scratchpad_dir`).
WorktreeCreate makes the worktree with `work.py new` and prints its path as the last line of stdout; when it
fails, it exits 1 with the reason on stderr, so that the creation fails and no wrong path goes back.
WorktreeRemove runs `work.py remove` (the verdict of the cleaning up): exit 0 when it removed the worktree, else
the reason on stderr and an exit not 0, so that Claude Code keeps it.
The files go under the session's `scratchpad_dir`: `messages/`, `handback/`, `hooks/`. The crash reports
are read from $ONSA_CRASH_REPORTS (default ~/Library/Logs/DiagnosticReports; the self-tests change it).
The watch of the memory (tools/watch.py, X-30) is the one of $ONSA_WATCH_MAIN (default the main tree of this
hook); SessionStart and each Bash start it when it is not running, but with $ONSA_WATCH=off (the self-tests').
"""
import datetime
import json
import os
import re
import shlex
import subprocess
import sys
import time
import traceback
from pathlib import Path

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOLS))
import handback  # noqa: E402
import repo  # noqa: E402
import watch  # noqa: E402

NO_GATE = ("t", "b", "advisor", "gap", "docs")  # rules/checks.md 4: the roles that never run the gate
NO_BUILD = ("advisor", "gap")  # nor build, test, run (they use the parent's binaries)
CLEANING = ("done", "close", "remove")  # the commands of tools/work.py that remove worktrees: the parent's alone
LONG = 600000  # the Bash timeout of the gate and of `bg.py wait` (rules/checks.md 4.1, rules/common.md 1.8)
CRATE_SRC = re.compile(r"(^|/)crates/[^/]+/src(/|$)")  # what the test role does not read (X9-46)
OWN_SRC = re.compile(r"(?<![^/])crates/onsa_tests/src/flow_ref(?=/|$)")  # but its own reference evaluator
PATHS = {"Read": ("file_path",), "Grep": ("path", "glob"), "Glob": ("path", "pattern")}  # the inputs that are paths
# a heredoc's operator (not `<<<`): its `-` and its word, quoted in part or in whole
DOC = re.compile(r"(?<!<)<<(?!<)(-?)[ \t]*((?:[^\s;&|()<>'\"\\`]|'[^']*'|\"(?:[^\"\\]|\\.)*\"|\\.)+)")
HELP = (["--help"], ["-h"])  # the gate's help alone: no run of the gate (M-6)
DUE_DOC = re.compile(r"^parent: \S+: .* after the docs check ")  # a document of `docs.py due` (counted, not listed)
SUMMARY_MAX, LOG_WIDTH = 2000, 100  # the state of SessionStart (X9-56) and the width of a line of its log
WATCH_LINES, WATCH_LINE = 3, 500  # the stops of the watch told after a Bash: the last lines, cut at a width
WRAPPERS = ("python3", "python", "sh", "bash", "zsh", "exec", "env", "time", "nohup", "command", "{", "!",
            "then", "do", "else", "elif", "if", "while")  # fmt: skip
WAIT, POLL = 10.0, 0.1  # SubagentStop: the seconds it waits at most for this call's report, and between its reads


def role_of(event):
    """The role of `repo.ROLES` the hook fires in: "parent" without `agent_type`, None for another agent."""
    kind = event.get("agent_type")
    return "parent" if not kind else next((r for r, d in repo.ROLES.items() if d == kind), None)


def scratch(event, sub):
    """`<scratchpad_dir>/<sub>`, made; None when the input has no scratchpad."""
    if not event.get("scratchpad_dir"):
        return None
    d = Path(event["scratchpad_dir"]) / sub
    d.mkdir(parents=True, exist_ok=True)
    return d


def new_file(d, prefix, suffix=""):
    """`<d>/<prefix><NNN><suffix>.md` with the next number from 001 among the files of `prefix`, made at once
    (two hooks never take one name)."""
    n = sum(1 for p in d.iterdir() if p.name.startswith(prefix))
    while True:
        n += 1
        path = d / f"{prefix}{n:03d}{suffix}.md"
        try:
            path.open("x").close()
            return path
        except FileExistsError:
            continue


safe = handback.safe


# ---------------------------------------------------------------- the shell line


def split_line(line):
    """The simple commands of a shell line, each its words with the quotes taken off: split at `;`, `&`, `|`,
    newlines, parentheses, backquotes and `$(` outside the quotes."""
    cmds, words, cur, quote, i = [], [], None, None, 0
    while i < len(line):
        ch = line[i]
        if quote:
            if ch == quote:
                quote = None
            elif ch == "\\" and quote == '"' and i + 1 < len(line):
                i += 1
                cur += line[i]
            else:
                cur += ch
        elif ch in "'\"":
            quote, cur = ch, cur or ""
        elif ch == "\\" and i + 1 < len(line):
            i += 1
            cur = (cur or "") + line[i]
        elif ch in " \t;&|\n()`" or line.startswith("$(", i):
            if cur is not None:
                words.append(cur)
            cur = None
            if ch not in " \t":
                cmds.append(words)
                words, i = [], i + line.startswith("$(", i)
        else:
            cur = (cur or "") + ch
        i += 1
    return cmds + [words + ([cur] if cur is not None else [])]


def commands_text(line):
    """`line` without its heredocs' bodies, and whether an operator's word is unquoted (X9-49). The operators are
    `<<WORD` and `<<-WORD` outside quotes and comments, more than one on a line too; a body runs from the next line
    to the line of the word alone (`<<-`: after its tabs), else to the end. A body whose word is quoted (in whole or
    in part, or with `\\`) gives nothing; an unquoted one gives the insides of its `$(…)` and backquotes, a line each.
    No other shell syntax is followed; what is not read as a body stays commands."""
    out, docs, unquoted, quote, i = [], [], False, None, 0
    while i < len(line):
        ch, start = line[i], i
        m = None if quote else DOC.match(line, i)
        if quote:
            if ch == quote:
                quote = None
            elif ch == "\\" and quote == '"':
                i += 1
        elif ch in "'\"":
            quote = ch
        elif ch == "\\":
            i += 1
        elif line.startswith("((", i):  # arithmetic (`$((1<<2))`) as it is, no operator in it
            end = line.find("))", i)
            i = (len(line) if end < 0 else end + 2) - 1
        elif ch == "#" and (i == 0 or line[i - 1] in " \t\n;&|()"):
            end = line.find("\n", i)
            i = (len(line) if end < 0 else end) - 1  # the comment as it is, up to its newline
        elif m:
            quoted = any(c in m[2] for c in "'\"\\")
            docs.append((m[1], "".join(sum(split_line(m[2]), [])), quoted))
            unquoted, i = unquoted or not quoted, m.end() - 1
        elif ch == "\n" and docs:
            rows, out = line[i + 1 :].split("\n"), out + ["\n"]
            for tabs, word, quoted in docs:
                n = next((k for k, r in enumerate(rows) if (r.lstrip("\t") if tabs else r) == word), len(rows))
                out += [] if quoted else [x + "\n" for x in substitutions("\n".join(rows[:n]))]
                rows = rows[n + 1 :]
            line, i, docs = "\n".join(rows), 0, []
            continue
        out.append(line[start : i + 1])
        i += 1
    return "".join(out), unquoted


def substitutions(body):
    """What the shell runs in an unquoted heredoc body: the insides of `$(…)` (to its `)`, quotes followed) and of
    backquotes, `\\$` and `\\`` plain; one without its end runs to the end of the body."""
    out, i = [], 0
    while i < len(body):
        if body[i] == "\\":
            i += 1
        elif body.startswith("$(", i):
            depth, quote, i = 1, None, i + 2
            start = i
            while i < len(body) and depth:
                if quote:
                    quote = None if body[i] == quote else quote
                elif body[i] in "'\"":
                    quote = body[i]
                else:
                    depth += (body[i] == "(") - (body[i] == ")")
                i += 1
            out.append(body[start : i - (depth == 0)])
            continue
        elif body[i] == "`":
            end = body.find("`", i + 1)
            end = len(body) if end < 0 else end
            out.append(body[i + 1 : end])
            i = end
        i += 1
    return out


def programs(line):
    """Each simple command of `line` from its program on: assignments, wrappers (`python3`, `env`, `then`, …)
    and the options right after a wrapper are dropped; `bg.py run DIR -- CMD…` gives CMD… as a command too."""
    out, todo = [], split_line(commands_text(line)[0])
    while todo:
        w, i = todo.pop(0), 0
        while i < len(w) and (re.match(r"[A-Za-z_][A-Za-z0-9_]*=", w[i]) or w[i] in WRAPPERS):
            i += 1
            while w[i - 1] in WRAPPERS and i < len(w) and w[i].startswith("-"):
                i += 1  # `python3 -B`, `env -i`
        w = w[i:]
        if w and name(w[0]) == "bg.py" and "--" in w:
            todo.insert(0, w[w.index("--") + 1:])
            w = w[: w.index("--")]
        if w:
            out.append(w)
    return out


def name(word):
    return word.rsplit("/", 1)[-1]


def runs_gate(cmds):
    return any(name(w[0]) in ("gate.sh", "gate.py") for w in cmds)


def runs_build(cmds):
    return any(name(w[0]) == "cargo" and next((x for x in w[1:] if x[:1] not in "-+"), None) in
               ("build", "test", "run", "clippy") for w in cmds)  # fmt: skip


def waits(cmds):
    return any(name(w[0]) == "bg.py" and w[1:2] == ["wait"] for w in cmds)


def cd_into_worktree(cmds, cwd):
    for w in cmds:
        if w[0] == "cd":
            target = next((x for x in w[1:] if not x.startswith("-")), None)
            if target is None:
                continue  # `cd` alone goes home
            path = os.path.normpath(os.path.join(cwd or "/", os.path.expanduser(target)))
            if "/.claude/worktrees/" in path + "/":
                return True
    return False


# ---------------------------------------------------------------- the events


def stop_reason(event, role):
    """Why the call is stopped (X9-42, 43, 46, 47, 50), with what to do instead; None: not stopped."""
    tool, inp = event.get("tool_name"), event.get("tool_input") or {}
    if tool in ("Agent", "Task") and inp.get("model") and str(inp.get("subagent_type", "")).startswith("onsa-"):
        return ("担当のモデルは定義の frontmatter で決まる（rules/process.md 8.6）。"
                "Agent の入力から `model` を外して呼ぶ")  # fmt: skip
    if role == "t" and tool in PATHS:
        parts = [str(inp.get(k) or "") for k in PATHS[tool]]
        if CRATE_SRC.search(OWN_SRC.sub("", "/".join(parts))):  # Glob's path and pattern, Grep's path and glob: one path
            return ("テストの担当は実装（`crates/*/src/`）を読まない（rules/process.md 8.5）。"
                    "仕様（spec/）と CLI の使い方（`onsa --help`）から書き、事例は `crates/*/tests/` と `tests/` を読む"
                    "（自分の成果物の参照評価器 `crates/onsa_tests/src/flow_ref/` は読める）")
    if tool != "Bash":
        return None
    cmds = programs(str(inp.get("command", "")))
    if role == "parent" and cd_into_worktree(cmds, event.get("cwd")):
        return ("親は担当の作業ツリーに cd しない（rules/leader.md 3.1）。"
                "`git -C <経路>` と絶対パスで読み、道具の作業ディレクトリは引数で渡す")  # fmt: skip
    if any(name(w[0]) == "fuzz.py" and "--deep" in w for w in cmds):
        return ("fuzz の `--deep`（数千段の入れ子の変異体）は直接回さない（この機械で落ちうる。rules/common.md 3.1・3.4）。"
                "段の終わりは gate の `fuzz-deep` が回す。`--deep` を外して回す")  # fmt: skip
    if role != "parent" and any(name(w[0]) == "work.py" and next((x for x in w[1:] if not x.startswith("-")), None)
                                in CLEANING for w in cmds):  # fmt: skip
        return ("作業ツリーの片付け（work.py done・close・remove）は親が回す（X-9）。"
                "担当は自分の作業ツリーを残したまま報告する")  # fmt: skip
    if role in NO_GATE and runs_gate([w for w in cmds if w[1:] not in HELP]):
        return (f"役割 {role} は gate を回さない（rules/checks.md 4 章の表）。"
                "表の「作業の途中」の確かめを使い、gate が要るときは報告に書いて親に頼む")  # fmt: skip
    if role in NO_BUILD and runs_build(cmds):
        return (f"役割 {role} はビルドとテストを回さない（rules/checks.md 4 章の表）。"
                "親が渡すバイナリを使い、要るものは報告に書いて親に頼む")  # fmt: skip
    return None


def watch_main():
    return Path(os.environ.get("ONSA_WATCH_MAIN") or watch.main_of(TOOLS.parent))


def watch_state():
    """Start the watch of the memory when it is not running (X-30); a line of its state."""
    if os.environ.get("ONSA_WATCH") == "off":
        return "watch: off (ONSA_WATCH=off)"
    try:
        pid = watch.ensure(watch_main())
    except Exception as e:  # noqa: BLE001 (the line says it; the hook goes on)
        return f"watch: cannot start ({type(e).__name__}: {str(e)[:200]})"
    return f"watch: running pid {pid}" if pid else "watch: started now"


def watch_seen(event):
    """The file of the size of the log of the watch that this agent (or the main session) has been told of."""
    return scratch(event, "hooks") / f"watch-log-seen-{safe(event.get('agent_id') or 'main')}"


def watch_size():
    log = watch.place(watch_main()) / "log"
    return log, (log.stat().st_size if log.exists() else 0)


def watch_news(event):
    """What to tell of the stops the watch logged since this agent's last Bash (its first Bash keeps the size
    in PreToolUse, so that a stop in that Bash is told), or None."""
    seen_file, (log, size) = watch_seen(event), watch_size()
    seen = int(seen_file.read_text(encoding="utf-8") or 0) if seen_file.exists() else None
    if seen != size:
        seen_file.write_text(str(size), encoding="utf-8")
    if seen is None or size <= seen:
        return None
    with log.open("rb") as f:
        f.seek(seen)
        new = [x for x in f.read().decode("utf-8", "replace").splitlines() if " kill" in x]
    if not new:
        return None
    shown = "\n".join(x[:WATCH_LINE] for x in new[-WATCH_LINES:])
    return (f"見張り（tools/watch.py）がメモリの上限を超えたプロセスを SIGKILL で止めた（{log}、{len(new)} 件）:\n{shown}\n"
            "自分の命令のプロセスか（cwd と args）を確かめ、同じ命令を回し直す前に原因を調べて報告に書く（rules/common.md 3.2）")


def pre_tool_use(event):
    out = {"hookEventName": "PreToolUse"}
    reason = stop_reason(event, role_of(event))
    if reason:
        return {"hookSpecificOutput": {**out, "permissionDecision": "deny", "permissionDecisionReason": reason}}
    inp = event.get("tool_input") or {}
    if event.get("tool_name") != "Bash":
        return None
    watch_state()
    if event.get("scratchpad_dir") and not watch_seen(event).exists():
        watch_seen(event).write_text(str(watch_size()[1]), encoding="utf-8")
    line = str(inp.get("command", ""))
    cmds = programs(line)
    if (runs_gate(cmds) or waits(cmds)) and not (isinstance(inp.get("timeout"), int) and inp["timeout"] >= LONG):
        out["updatedInput"] = {**inp, "timeout": LONG}  # the whole input (X9-52); no permissionDecision
    if commands_text(line)[1] and "python" in line:
        out["additionalContext"] = ("引用符の無いヒアドキュメントは、本文のバッククォートと `$` をシェルで展開する。"
                                    "Python を渡すときは `<<'EOF'` と囲み、引数は sys.argv で渡す（rules/common.md 1.5）")
    return {"hookSpecificOutput": out} if len(out) > 1 else None


def post_tool_use(event):
    tool, inp = event.get("tool_name"), event.get("tool_input") or {}
    if tool == "SendMessage":  # X9-54
        if event.get("scratchpad_dir"):
            path = new_file(scratch(event, "messages"), "", f"-{safe(inp.get('to'))}")
            sender = event.get("agent_type") or "main"
            path.write_text(f"from: {sender}\nto: {inp.get('to')}\n\n{inp.get('message', '')}\n", encoding="utf-8")
        return None
    if tool != "Bash" or not event.get("scratchpad_dir"):
        return None
    told = [x for x in (crash_news(event), watch_news(event)) if x]
    return {"hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": "\n".join(told)}} if told else None


def crash_news(event):
    """What to tell of the crash reports of onsa that are new since the last Bash of this session, or None."""
    reports = Path(os.environ.get("ONSA_CRASH_REPORTS") or Path.home() / "Library/Logs/DiagnosticReports")
    now = sorted(p.name for p in reports.glob("onsa*.ips")) if reports.is_dir() else []
    seen_file = scratch(event, "hooks") / "crash-reports-seen"
    first = not seen_file.exists()
    seen = set() if first else set(seen_file.read_text(encoding="utf-8").split("\n"))
    new = [n for n in now if n not in seen]
    if new or first:
        seen_file.write_text("\n".join(sorted(seen | set(now))), encoding="utf-8")
    if first or not new:
        return None
    return (f"onsa のクラッシュの報告が新しく出た（{reports}）: {', '.join(new)}。"
            "どのコマンドで出たかを確かめ、報告に書く（rules/common.md 3.1）")


def run(args, cwd, ok=(0,)):
    """The stdout of `args`, or a line that says why there is none."""
    try:
        r = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired) as e:
        return f"({args[0]}: {e})"
    if r.returncode in ok:
        return r.stdout.rstrip()  # the leading spaces of `git status --short` stay
    return f"({' '.join(args[:3])}: exit {r.returncode} {r.stderr.strip()[:200]})"


def state(cwd):
    """The state at the start of a session and after a compaction (X9-56); the summary lines are the tools'."""
    import gate_runs
    import gate_steps

    status = run(["git", "status", "--short"], cwd).splitlines()
    branches = [b for b in run(["git", "branch", "--format=%(refname:short)"], cwd).splitlines()
                if b not in ("dev", "main")]  # fmt: skip
    due = run([sys.executable, "-B", str(TOOLS / "docs.py"), "due", "--root", cwd], cwd, (0, 3)).splitlines()
    main = repo.main_tree(cwd) or Path(cwd)
    try:
        auto = gate_runs.auto_line(main, gate_runs.read_history(main)[0], gate_steps.SHARDS)
    except Exception as e:  # noqa: BLE001 (the line says it; the rest of the state still helps)
        auto = f"auto sweep: cannot read the history of the main tree ({e})"
    agents = sorted(p.stem for p in (Path(cwd) / ".claude" / "agents").glob("onsa-*.md"))
    trees = [" ".join(x.split()) for x in run(["git", "worktree", "list"], cwd).splitlines()]
    parts = ["状態（tools/hooks/claude_hook.py SessionStart）", "git log --oneline -3:",
             *[x[:LOG_WIDTH] for x in run(["git", "log", "--oneline", "-3"], cwd).splitlines()],
             f"git status --short: {len(status)} 件", *status[:10],
             f"git worktree list: {len(trees)} 件", *trees[:10],
             f"dev・main の外の枝: {len(branches)}",
             *[x for x in due if not DUE_DOC.match(x)], f"docs due の文書: {sum(bool(DUE_DOC.match(x)) for x in due)}",
             auto, watch_state(),
             f"担当の定義: {' '.join(agents)}"]  # fmt: skip
    text = "\n".join(parts)
    return text if len(text) <= SUMMARY_MAX else text[: SUMMARY_MAX - 1] + "…"


def session_start(event):
    cwd = event.get("cwd") or os.environ.get("CLAUDE_PROJECT_DIR") or os.getcwd()
    return {"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": state(cwd)}}


def made_after(d, since):
    """Whether the line `d` of a record was made after the time `since` (seconds; None: always), by its
    `timestamp` (made, not written); a line without one is not."""
    if since is None:
        return True
    try:
        return datetime.datetime.fromisoformat(d["timestamp"].replace("Z", "+00:00")).timestamp() > since
    except (KeyError, TypeError, AttributeError, ValueError):
        return False


def report_since(record, since):
    """(the last report in the record made after `since`, or None; the seconds waited): the record read on as it
    grows, whole lines only, until such a report is there or WAIT seconds have gone. The report reaches the record
    after the hook starts (X-11: not yet there 0.3 to 2.4 seconds after the SubagentHandback in session 58)."""
    found, rest, start = None, b"", time.monotonic()
    with Path(record).open("rb") as f:
        while True:
            *lines, rest = (rest + f.read()).split(b"\n")
            for line in lines:
                try:
                    d = json.loads(line)
                except ValueError:  # not JSON, not UTF-8
                    continue
                r = handback.report_in(d)
                found = r if r is not None and made_after(d, since) else found
            waited = time.monotonic() - start
            if found is not None or waited >= WAIT:
                return found, waited
            time.sleep(POLL)


def subagent_stop(event):
    """X9-59, X9-61, X-11: the report of this call and the usage of the agent, in `handback/`. No output of
    SubagentStop reaches the parent (`additionalContext` and `decision: block` keep the subagent running), so the
    usage is the head line. This call's report is the last one made after the agent's last stop (its time in
    `hooks/<prefix>stopped`): a report of the call before, written late, is not taken. When none comes within WAIT
    seconds, the body says so with the command that takes the report out later."""
    start = time.time()
    kind, record = event.get("agent_type"), event.get("agent_transcript_path")
    if not kind or not record or not event.get("scratchpad_dir"):
        return None  # Claude Code's own agents have no agent_type
    record, prefix = Path(record).expanduser(), handback.report_prefix(kind, event.get("agent_id"))
    stopped = scratch(event, "hooks") / f"{prefix}stopped"
    try:
        since = float(stopped.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        since = None
    report, waited = report_since(record, since)
    stopped.write_text(repr(start), encoding="utf-8")
    s = handback.stats(record)
    head = (f"usage: calls {s['calls']}, largest context {s['largest']:,}, API-equivalent ${s['cost']:,.1f}"
            + (f"; 担当の文脈の予算（{handback.CONTEXT_BUDGET:,}）を超えた: 次の単位か直しは新しい担当へ（rules/leader.md 2.6）"
               if s["largest"] > handback.CONTEXT_BUDGET else ""))  # fmt: skip
    path = new_file(scratch(event, handback.REPORTS), prefix)
    if report is not None:
        body = report
    else:
        body = (f"{handback.NO_BODY}今の呼び出しの SubagentHandback が、{waited:.1f} 秒待っても記録に無い。"
                f"最後の文: {event.get('last_assistant_message')!r}）\n取り出し直す: python3 -B tools/handback.py save "
                f"{shlex.quote(str(record))} {shlex.quote(str(path))}")  # fmt: skip
    path.write_text(handback.saved(head, body), encoding="utf-8")
    return None


def worktree_create(args):
    """X9-13: the worktree of the hook's `name` in the main tree of its `cwd` (`work.new`), its path the last line."""
    import work

    try:
        event = json.loads(args.stdin.read() or "{}")
        path = work.new(str(event["name"]), event.get("cwd") or os.environ.get("CLAUDE_PROJECT_DIR") or os.getcwd())
    except Exception as e:  # noqa: BLE001 (any failure fails the creation: no path goes back)
        sys.stderr.write(f"WorktreeCreate: {type(e).__name__}: {e}\n")
        return 1
    print(path)
    return 0


def worktree_remove(args):
    """X9-16: `work.py remove` on the hook's `worktree_path` with its `session_id` and `scratchpad_dir`; the main
    tree is the path's, else its `cwd`'s. Its lines go to stderr, nothing to stdout. Exit 0 when removed (or nothing
    was there); else not 0 (it stays), an error or a usage error in one line."""
    import contextlib
    import io

    import work

    buf = io.StringIO()
    try:
        event = json.loads(args.stdin.read() or "{}")
        path = event["worktree_path"]
        if not isinstance(path, str) or not os.path.isabs(path):
            raise ValueError(f"worktree_path is not an absolute path: {path!r}")
        tops = (path, event.get("cwd"), os.environ.get("CLAUDE_PROJECT_DIR"))
        where = next((w for w in tops if w and repo.main_tree(w)), os.getcwd())
        argv = ["remove", path, "--main", str(where)]
        for flag, key in (("--session", "session_id"), ("--scratchpad", "scratchpad_dir")):
            argv += [flag, str(event[key])] if event.get(key) else []
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
            code = work.main(argv)
    except SystemExit as e:  # argparse: its last line is the reason
        last = buf.getvalue().strip().splitlines()[-1:] or [f"exit {e.code}"]
        sys.stderr.write(f"WorktreeRemove: {last[0]}\n")
        return 1
    except Exception as e:  # noqa: BLE001 (any failure keeps the worktree)
        sys.stderr.write(buf.getvalue() + f"WorktreeRemove: {type(e).__name__}: {e}\n")
        return 1
    sys.stderr.write(buf.getvalue())
    return code


# ---------------------------------------------------------------- the subcommands


def hook(fn):
    """The run of an event: the JSON of stdin to `fn`, its output to stdout; any error logged, exit 0."""

    def go(args):
        event = {}
        try:
            event = json.loads(args.stdin.read() or "{}")
            out = fn(event)
            if out:
                print(json.dumps(out, ensure_ascii=False))
        except Exception as e:  # noqa: BLE001 (a hook never stops the session for its own error)
            line = f"{args.cmd}: {type(e).__name__}: {e} ({traceback.extract_tb(e.__traceback__)[-1].lineno})\n"
            try:
                with (scratch(event, "hooks") / "errors.log").open("a", encoding="utf-8") as f:
                    f.write(line)
            except Exception:  # noqa: BLE001 (no scratchpad, or not a dict)
                sys.stderr.write(line)
        return 0

    return go


EVERY = tuple(repo.ROLES)
EX = "echo '{\"tool_name\":\"Bash\",\"tool_input\":{\"command\":\"tools/gate.sh --work X-9/U3\"}}' | python3 -B "
C = repo.Command  # (add_arguments, run, roles, purpose, when, example); the help is `help` (repo.parse_command)
COMMANDS = {
    "PreToolUse": C(lambda p: None, hook(pre_tool_use), EVERY,
                    "道具の呼び出しの前に、止めるもの（担当の作業ツリーへの cd、担当の model、fuzz --deep、役割の gate とビルド、担当の work.py の片付け、"
                    "テストの担当の crates/*/src）を止め、Bash の前に見張り（watch.py）が動いていなければ起動し、gate と bg.py wait の timeout を 600000 にし、引用符の無いヒアドキュメントを知らせる",
                    "設定の PreToolUse（matcher `Bash|Agent|Read|Grep|Glob`）が呼ぶ。止めた理由の文に代わりにすることがある",
                    EX + "tools/hooks/claude_hook.py PreToolUse"),
    "PostToolUse": C(lambda p: None, hook(post_tool_use), EVERY,
                     "SendMessage の宛先と本文を scratchpad の messages/ に控え、Bash の後に onsa のクラッシュの報告と、見張り（watch.py）が止めたプロセスが新しく出たら知らせる",
                     "設定の PostToolUse（matcher `Bash|SendMessage`）が呼ぶ。控えは `<scratchpad>/messages/<連番>-<宛先>.md`",
                     "echo '{\"tool_name\":\"SendMessage\",\"tool_input\":{\"to\":\"main\",\"message\":\"…\"},"
                     "\"scratchpad_dir\":\"/tmp/s\"}' | python3 -B tools/hooks/claude_hook.py PostToolUse"),
    "SessionStart": C(lambda p: None, hook(session_start), ("parent",),
                      "セッションの始めと圧縮の後に、状態の要約（git、作業ツリー、枝、docs due、網羅の検査、見張り、担当の定義）を文脈に足す（見張りが動いていなければ起動する）",
                      "設定の SessionStart（matcher `startup|resume|compact`）が呼ぶ。2,000 字以内",
                      "echo '{\"cwd\":\"/Users/centrevillage/projects/onsalang\"}' | python3 -B tools/hooks/claude_hook.py SessionStart"),
    "SubagentStop": C(lambda p: None, hook(subagent_stop), ("parent",),
                      f"担当が止まるたびに、今の呼び出しの報告（その SubagentHandback が記録に届くまで {WAIT:g} 秒まで待つ。届かなければ本文なしと取り出し直す命令）と"
                      "呼び出しの数・文脈の最大・API 換算を scratchpad の handback/ に保存する",
                      "設定の SubagentStop が呼ぶ。`<scratchpad>/handback/<agent_type>-<agent_id>-<連番>.md` の頭の行が使用量で、"
                      "文脈の予算を超えたら引き継ぎの目安を添える",
                      "echo '{\"agent_type\":\"onsa-impl\",\"agent_id\":\"a1\",\"agent_transcript_path\":\"…/agent-a1.jsonl\","
                      "\"scratchpad_dir\":\"/tmp/s\"}' | python3 -B tools/hooks/claude_hook.py SubagentStop"),
    "WorktreeCreate": C(lambda p: None, worktree_create, ("parent",),
                        "担当や --worktree の作業ツリーを、Claude Code の git の作り方に代えて work.py new で dev から作り、経路を最後の行に出す",
                        "設定の WorktreeCreate が呼ぶ。同じ名前の枝か経路があるときなど、作れなければ終了 1 で理由を stderr に書き、作成を失敗させる",
                        "echo '{\"name\":\"agent-a1\",\"cwd\":\"/Users/centrevillage/projects/onsalang\"}' "
                        "| python3 -B tools/hooks/claude_hook.py WorktreeCreate"),
    "WorktreeRemove": C(lambda p: None, worktree_remove, ("parent",),
                        "Claude Code が作業ツリーを消すときに、work.py remove の片付けの判定を当て、消せるなら消して終了 0、残すなら理由を stderr に書いて 0 でない終了にする",
                        "設定の WorktreeRemove が呼ぶ（--worktree のセッションの終わり、ExitWorktree など。担当の終わりには呼ばれない）",
                        "echo '{\"worktree_path\":\"/Users/centrevillage/projects/onsalang/.claude/worktrees/agent-a1\",\"session_id\":\"s\"}' "
                        "| python3 -B tools/hooks/claude_hook.py WorktreeRemove"),
}  # fmt: skip


def main(argv=None, stdin=None):
    args = repo.parse_command("claude_hook.py", __doc__.split("\n")[0], COMMANDS, argv,
                              lambda p: p.set_defaults(stdin=stdin or sys.stdin))  # fmt: skip
    return args.run_(args)


if __name__ == "__main__":
    sys.exit(main())
