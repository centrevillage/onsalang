#!/usr/bin/env python3
"""Show the public declarations and doc comments of the formatted std sources (S-1449)."""
import difflib
import re
import sys
from collections import defaultdict

sys.dont_write_bytecode = True
import repo  # noqa: E402

ROOT = repo.ROOT
DECL = re.compile(r"(?:(pub|priv) )?((?:(?:target|rt|blocking) )*)(fn|flow|const|type|struct|enum|trait|effect) (\w+)")


def clean(line):
    if re.match(r" *//(?:!|/(?!/))", line):
        return line
    return re.sub(r'("(?:\\.|[^"\\])*")|//.*', r"\1", line).rstrip()


def blocks(rel, lines, indent):
    """A declaration starts at its own indentation. Closing delimiters still belong to it."""
    continuation = (" ", "}", ")", "]", "{")
    i, docs = 0, []
    while i < len(lines):
        n, line = lines[i]
        head = line[len(indent):]
        if not line.startswith(indent) or head.startswith(continuation):
            raise repo.RepoError(f"{rel}:{n}: unexpected indentation or delimiter")
        end = i + 1
        while end < len(lines) and lines[end][1][len(indent):].startswith(continuation):
            end += 1
        if head.startswith(("///", "@")):
            docs.extend(s for _, s in lines[i:end])
        else:
            yield head, docs, lines[i:end]
            docs = []
        i = end
    if docs:
        raise repo.RepoError(f"{rel}:{n}: no declaration after doc or attribute")


def declarations(rel, lines, methods, scope=""):
    for head, docs, block in blocks(rel, lines, "  " if scope else ""):
        n, first = block[0]
        error = repo.RepoError(f"{rel}:{n}: unexpected declaration in {scope or 'module'}")
        text = "\n".join(line for _, line in block)
        if scope in ("struct", "enum"):
            if head.startswith("priv "):
                continue
            if not re.match(r"\w+: " if scope == "struct" else r"\w+(?:[(,]|$)", head):
                raise error
            yield None, "\n".join([*docs, text])
            continue
        if not scope and head.startswith("use "):
            continue
        if not scope and re.match(r"impl[ \[]", head):
            kind, name = "impl", None
        else:
            match = DECL.match(head)
            if not match:
                raise error
            visibility, modifiers, kind, name = match.groups()
            if visibility == "priv" or (not visibility and scope not in ("trait", "effect")):
                continue
        if kind in ("fn", "flow"):
            # Effect sets, including those of function parameters, are part of the signature.
            braces = re.finditer(r"(?m)^ *///.*|(?<!\buses )\{", text)
            body = next((m for m in braces if m[0] == "{"), None)
            if body:
                if not text.endswith("}"):
                    raise error
                text = text[:body.start()] + "{ … }"
            elif "target" not in modifiers and scope not in ("trait", "effect"):
                raise error
        elif kind not in ("const", "type"):
            if not scope and first.endswith(" {") and block[-1][1] == "}":
                inner = block[1:-1]
            elif not scope and len(block) == 1 and " {" in first and first.endswith("}"):
                first, content = first.split(" {", 1)
                first += " {"
                content = content[:-1].strip()
                fields = re.split(r", (?=(?:priv )?\w+: )", content) if kind == "struct" else [content]
                comma = "," if kind in ("struct", "enum") else ""
                inner = [(n, "  " + field + comma) for field in fields if field]
            else:
                raise error
            members = list(declarations(rel, inner, methods, kind))
            if kind == "impl":
                if not members:
                    continue
                for member, signature in members:
                    methods[member].append("\n".join([*docs, first, signature, "}"]))
            text = "\n".join([first, *(s for _, s in members), "}"]) if members else first + "}"
        yield name, "\n".join([*docs, text])


def show(args):
    api = defaultdict(list)
    modules = {}
    for path in sorted((ROOT / "std").rglob("*.onsa")):
        rel = path.relative_to(ROOT)
        module = ".".join(rel.with_suffix("").parts[1:])
        lines = [(n, s) for n, line in enumerate(repo.read(ROOT, rel).splitlines(), 1) if (s := clean(line))]
        start = next((i for i, (_, s) in enumerate(lines) if not s.startswith("//!")), len(lines))
        doc = [s for _, s in lines[:start]]
        modules[module] = doc[0][3:].strip() if doc else ""
        api[module] = ["\n".join(doc)] if doc else []
        names = defaultdict(list)
        for name, text in declarations(rel, lines[start:], names):
            api[module].append(text)
            if name:
                names[name].append(text)
        for name, texts in names.items():
            api[f"{module}.{name}"] = texts
    if not modules:
        raise repo.RepoError("std/: no .onsa files")
    if not args.names:
        for module, summary in sorted(modules.items()):
            print(f"{module}  {summary}".rstrip())
    missing = False
    for name in args.names:
        if name not in api:
            near = difflib.get_close_matches(name, api, cutoff=0)
            print(f"{name}: not found; closest: {', '.join(near)}", file=sys.stderr)
            missing = True
        elif api[name]:
            print("\n\n".join(api[name]))
    return int(missing)


def show_args(p):
    p.add_argument("names", nargs="*", help="モジュールか、モジュールの中の名前（複数可）")


COMMANDS = {
    "show": repo.Command(show_args, show, ("t", "i", "b", "parent"),
                         "std の公開の署名と doc を出す。名前が無ければモジュールの一覧。show は省略できる",
                         "本体を見ずに std の API を読み、期待値を書くとき",
                         "std_api.py dsp.iir_up2 math.exp core.num"),
}


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    if not argv or argv[0] not in (*COMMANDS, "help", "-h", "--help"):
        argv.insert(0, "show")
    args = repo.parse_command("std_api.py", __doc__, COMMANDS, argv)
    try:
        return args.run_(args)
    except repo.RepoError as e:
        print(e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
