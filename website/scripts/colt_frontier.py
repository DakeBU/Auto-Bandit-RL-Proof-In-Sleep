"""COLT discovery records. No status here can admit a theorem or a dependency."""
import argparse
import json
import os
import re
import sys
from datetime import date, datetime, timezone
from html import escape as esc
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "website/content/colt_frontier.json"
PAGE = "banditrlwiki/colt/index.html"
REPO = "https://github.com/DakeBU/Auto-Bandit-RL-Proof-In-Sleep"
SHA = r"[0-9a-f]{40}"


def validate(data):
    if data["version"] != 1:
        raise ValueError("Unsupported registry")
    date.fromisoformat(data["reviewed"])
    ids = set()
    for group in ("upstreams", "problems"):
        if not data[group]:
            raise ValueError("Empty registry")
        for row in data[group]:
            if not re.fullmatch("[a-z][a-z0-9-]*", row["id"]) or row["id"] in ids:
                raise ValueError("Invalid or duplicate id")
            ids.add(row["id"])
    sources = {u["id"] for u in data["upstreams"]}
    for u in data["upstreams"]:
        if not (re.fullmatch(SHA, u["pin"]) and re.fullmatch(r"[\w.-]+/[\w.-]+", u["repo"], re.ASCII)
                and re.fullmatch(r"[\w./-]+", u["path"], re.ASCII) and ".." not in u["path"]
                and u["branch"] in ("main", "master")):
            raise ValueError("Invalid upstream coordinates")
        if u["mode"] not in {"design", "reference-only", "candidate", "locked dependency"}:
            raise ValueError("Unknown intake class")
        if u["repo"] == "Colombo-frontier/Colombo_Lean" and u["mode"] != "reference-only":
            raise ValueError("No blanket license")
        if not all(u[k].strip() for k in ("license", "toolchain", "role")):
            raise ValueError("Missing provenance")
    for p in data["problems"]:
        if not p["watch"] or set(p["watch"]) - sources:
            raise ValueError("Unknown upstream")
        if not re.fullmatch(r"v\d+/[a-z0-9-]+", p["paper"]) or not re.fullmatch(r"\d{4}\.\d{5}v[1-9]\d*", p["follow"]):
            raise ValueError("Require PMLR and versioned follow-up")
        if p["effect"] not in {"Trade-off", "Special case", "Negative result", "Model audit"}:
            raise ValueError("Unreviewed literature status")
        if not all(p[k].strip() for k in "title area source result model question upper lower gap attack challenge leaf trap declaration local".split()):
            raise ValueError("Incomplete problem")
    return data


def load():
    data = validate(json.loads(DATA.read_text(encoding="utf-8")))
    pins = {u["repo"]: u["pin"] for u in data["upstreams"]}
    intake = json.loads((ROOT / "research-wiki/openai-math-2026-intake.json").read_text(encoding="utf-8"))
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    if (pins["openai/math"] != intake["upstream"]["commit"] or
            pins["leanprover-community/mathlib4"] != next(m["rev"] for m in packages if m["name"] == "mathlib")):
        raise ValueError("Synchronize the intake and Lake records")
    return data


def packet(data, key):
    p = next((p for p in data["problems"] if p["id"] == key), None)
    if not p:
        raise ValueError("Unknown problem")
    return {"reviewed": data["reviewed"], "problem": p,
            "source": "https://proceedings.mlr.press/" + p["paper"] + ".html",
            "follow_up": "https://arxiv.org/abs/" + p["follow"],
            "intake": [u for u in data["upstreams"] if u["id"] in p["watch"]],
            "gate": ["Recheck later literature. Freeze source and model before proof search.",
                     "Compare the algorithm and hard instance under identical feedback and cost.",
                     "Preserve failed reductions and record which hypothesis broke.",
                     "Require a Statement Seal, local Lean checks and independent semantic review before admission."],
            "status": "Discovery only. No local solution or novelty claim."}


def fetch(path):
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "BanditRLlib-source-watch"}
    if os.getenv("GITHUB_TOKEN"):
        headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
    with urlopen(Request("https://api.github.com/repos/" + path, headers=headers), timeout=25) as r:
        return json.load(r)


def changed_files(u, head, get):
    """Use blob equality under the watched path even when Compare cuts off early."""
    def snapshot(sha):
        prefix = ""
        base = u["repo"] + "/git/trees/"
        for part in u["path"].split("/"):
            listing = get(base + sha)
            if listing["truncated"]:
                raise ValueError("Incomplete listing")
            entry = next((item for item in listing["tree"] if item["path"] == part), None)
            if entry is None:
                return {}
            prefix += part
            sha = entry["sha"]
            if entry["type"] == "blob":
                return {prefix: sha} if prefix == u["path"] else {}
            prefix += "/"
        result = get(base + sha + "?recursive=1")
        if result["truncated"]:
            raise ValueError("Incomplete tree")
        return {prefix + f["path"]: f["sha"] for f in result["tree"] if f["type"] == "blob"}
    before, after = snapshot(u["pin"]), snapshot(head)
    if not before:
        raise ValueError("Missing baseline path")
    changed = sorted(k for k in before.keys() | after.keys() if before.get(k) != after.get(k))
    priority = re.compile("bandit|martingale|hellinger|kl[dt]|measure|gaussian|tail|conditional|concentration", re.I)
    changed.sort(key=lambda name: not priority.search(name))
    return {"count": len(changed), "sample": changed[:15]}


def watch(data, get=fetch):
    rows = []
    for u in data["upstreams"]:
        row = {"repo": u["repo"], "baseline": u["pin"], "mode": u["mode"],
               "consumers": [p["id"] for p in data["problems"] if u["id"] in p["watch"]]}
        rows.append(row)
        try:
            head = get(u["repo"] + "/commits/" + u["branch"])["sha"]
            if not re.fullmatch(SHA, head):
                raise ValueError("Invalid head")
            row.update(head=head, status="unchanged")
            if head == u["pin"]:
                continue
            diff = u["pin"] + "..." + head
            row.update(status="review", compare=f"https://github.com/{u['repo']}/compare/{diff}")
            result = get(u["repo"] + "/compare/" + diff + "?per_page=1")
            row["watched_path"] = changed_files(u, head, get)
            files = result["files"]
            hits = [f["filename"] for f in files if any(
                name.startswith(u["path"]) or re.search(r"license|toolchain|lakefile|manifest|hellinger|bandit|martingale", name, re.I)
                for name in (f["filename"], f.get("previous_filename", "")))]
            row.update(relation=result["status"], sample=hits[:15], files_returned=len(files),
                       scope="Non-exhaustive. Inspect the full comparison, including license and toolchain.")
        except (OSError, KeyError, ValueError, TypeError) as exc:
            row.update(status="unavailable", error=type(exc).__name__)
    return {"checked": datetime.now(timezone.utc).isoformat(), "observations": rows}


def build(output, declarations, verified, generated, layout, write, decl_link):
    data = load()
    names = {u["id"]: u["repo"].split("/")[1] for u in data["upstreams"]}
    target = output / PAGE
    target.parent.mkdir(parents=True, exist_ok=True)
    cards = []
    for raw in data["problems"]:
        task = packet(data, raw["id"])
        p = {k: esc(v) for k, v in raw.items() if isinstance(v, str)}
        route = f'<a href="../cases/{p["case"]}/index.html">Compare nearby Wiki model</a> · ' if "case" in p else ""
        href = decl_link(PAGE, declarations[raw["declaration"]])
        links = " · ".join(f'<a href="#{u}">{esc(names[u])}</a>' for u in raw["watch"])
        formula = f'<p class="colt-formula">{p["formula"]}</p>' if "formula" in p else ""
        (target.parent / (p["id"] + ".json")).write_text(json.dumps(task, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        cards.append(f"""
<article class="colt-card" id="{p['id']}" data-colt-area="{p['area']}">
  <header><span class="panel-kicker">{p['area']} · {p['effect']}</span>
    <h3><a href="#{p['id']}">{p['title']}</a></h3><p>{p['question']}</p></header>
  <p class="colt-track"><a href="{task['source']}">{p['source']}</a> → <a href="{task['follow_up']}">{p['result']} ({p['follow']})</a></p>
  <p><strong>Experiment.</strong> {p['model']}</p>
  <div class="colt-pair"><div><h4>Reported upper bound</h4>{p['upper']}</div>
    <div><h4>Lower bound or obstruction</h4>{p['lower']}</div></div>{formula}
  <p><strong>Check before transfer.</strong> {p['gap']}</p>
  <details><summary>Investigate both directions</summary>
    <ol><li><strong>Algorithm.</strong> {p['attack']}</li><li><strong>Hard instance.</strong> {p['challenge']}</li></ol>
    <p>{route}<a href="{href}"><code>{p['declaration']}</code></a></p>
    <p>{p['local']}</p><p><strong>Failure to avoid.</strong> {p['trap']}</p>
    <p>Upstream checks · {links}</p></details>
  <footer><strong>First task</strong><p>{p['leaf']}</p><a href="{p['id']}.json" download>Download task packet ↓</a></footer>
</article>""")
    jumps = "".join(f'<a href="#{p["id"]}">{esc(p["title"])}</a>' for p in data["problems"])
    refs = []
    for raw in data["upstreams"]:
        u = {k: esc(v) for k, v in raw.items()}
        base = "https://github.com/" + u["repo"]
        kind = "blob" if u["path"].endswith(".lean") else "tree"
        refs.append(f"""<article id="{u['id']}" class="info-card"><span class="panel-kicker">{u['mode']}</span>
<h3><a href="{base}/{kind}/{u['pin']}/{u['path']}">{u['repo']}</a></h3>
<p>{u['role']}</p><p>{u['license']}<br>{u['toolchain']}</p>
<a href="{base}/commit/{u['pin']}"><code>{u['pin'][:10]}</code></a> ·
<a href="{base}/compare/{u['pin']}...{u['branch']}">Compare with latest ↗</a></article>""")
    body = f"""
<section class="hero wiki-hero" id="overview"><p class="eyebrow">BanditRLwiki · Source review {data['reviewed']}</p>
<h1>COLT problem atlas</h1><p class="lede">What changed after the open problem was posed? Follow each question from the original model to a later claim and a first check in Lean.</p>
<p>Selected problems only. The bounds below are attributed to their authors. No local solution, current open status or novelty is certified here.</p>
<p><a href="#problems">{len(cards)} problems</a> · <a href="#sources">{len(refs)} upstreams</a> · <a href="#contribute">Contribute</a></p>
<nav class="colt-jumps" aria-label="Jump to a problem">{jumps}</nav></section>
<section id="problems"><h2>From question to proof task</h2>
<div id="colt-filters" hidden><label>Search questions and methods <input type="search" placeholder="e.g. Gaussian"></label>
<label>Area <select><option value="">All areas</option><option>Bandits</option><option>RL</option></select></label>
<output aria-live="polite"></output><button type="button">Reset</button></div>
{''.join(cards)}</section>
<section id="sources"><h2>Upstream watch</h2>
<p>These are review baselines. Compare a pin with its moving branch or inspect the <a href="{REPO}/actions/workflows/colt-watch.yml">scheduled reports</a>. A changed file triggers inspection only. See the <a href="{REPO}/tree/main/research-wiki/colt#upstream-review">first report</a>.</p>
<div class="card-grid">{''.join(refs)}</div></section>
<section id="contribute"><h2>Return evidence to the library</h2>
<p>Choose a task, freeze its assumptions, and test the proposed algorithm against a hard instance. Record failed reductions alongside the surviving lemmas. Submit the exact statement and source for independent review before updating the proof graph.</p>
<p><a href="{REPO}/tree/main/research-wiki/colt">Contributor guide</a> · <a href="../frontier/index.html">Formalization frontier</a> · <a href="../../lean-graph/index.html">Lean Graph</a> · <a href="../../banditrlbench/review/index.html">QA review</a></p>
<p>Design reference · Zhang et al., <a href="https://arxiv.org/abs/2611.23080v2">Colombo</a> · <a href="https://colombo-frontier.github.io/">project and results</a>.</p></section>"""
    write(output, PAGE, layout(PAGE, "COLT problem atlas", body,
          [("overview", "Overview"), ("problems", "Questions"), ("sources", "Upstream watch"), ("contribute", "Contribute")],
          "colt-atlas", verified, generated, extra_scripts=("static/colt.js",)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["list", "packet", "watch"])
    parser.add_argument("key", nargs="?")
    args = parser.parse_args()
    data = load()
    if args.action == "list":
        for p in data["problems"]:
            print(p["id"], p["title"])
        return 0
    if args.action == "packet":
        print(json.dumps(packet(data, args.key), indent=2))
        return 0
    report = watch(data)
    print(json.dumps(report, indent=2))
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
            print("## COLT upstream checks\n\nReview only. Pins stay fixed.\n", file=out)
            for row in report["observations"]:
                link = f" [Compare]({row['compare']})" if "compare" in row else ""
                count = row.get("watched_path", {}).get("count")
                if count is not None:
                    link += f" · {count} files changed under tracked path"
                print(f"- {row['repo']} **{row['status']}**{link} · {', '.join(row['consumers'])}", file=out)
    return int(any(r["status"] == "unavailable" for r in report["observations"]))


if __name__ == "__main__":
    sys.exit(main())
