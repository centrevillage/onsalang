"""書き手ごとの作業場所と指示を作る: python3 -B setup.py <作業場所の絶対パス>。先に <作業場所>/kit/ に onsa-real と docs/ を置く（../README.md）。"""
import sys, pathlib, os
h = pathlib.Path(__file__).parent; lab = pathlib.Path(sys.argv[1]).resolve()
brief = (h/"brief.md").read_text(); wrap = (h/"onsa-wrapper.sh").read_text()
for line in (h/"writers.tsv").read_text().split("\n"):
    if not line: continue
    w, topic, docs = line.split("\t"); d = lab/w
    for s in ("bin","pkg","repro","host","verify"): (d/s).mkdir(parents=True, exist_ok=True)
    (d/"BRIEF.md").write_text(brief.replace("@DOCS@", (h/f"docs-{docs}.txt").read_text().strip()).replace("@TOPIC@", (h/"topics"/f"{topic}.txt").read_text().strip()).replace("@LAB@", str(lab)).replace("@W@", w))
    p = d/"bin"/"onsa"; p.write_text(wrap.replace("@LOG@", str(d/".onsa-log")).replace("@WORK@", str(d)).replace("@LAB@", str(lab))); os.chmod(p, 0o755)
