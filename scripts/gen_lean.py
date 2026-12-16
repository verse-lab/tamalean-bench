#!/usr/bin/env python3
"""Generate one Lean module per model in the Lean side's scope: Bench/<id>.lean.

The module is plain Tamalean: it reads the model with Tamalean's `.spthy` reader and proves its
lemmas with `certify_theory`, which proves a file's lemmas as `tamarin-prover --prove` does (the
`[sources]` lemmas by induction, the table they refine, then the other lemmas in file order, by
induction for `[use_induction]`, each with the lemmas Tamarin reuses):

  import Tamalean.Core
  import Tamalean.Theories
  set_option tamalean.timing "json"
  tamarin_theory_file "../../models/<id>/<file>.spthy" restating_non_redundant [l, …]
  certify_theory «Theory» 1000

* **Fuel** `FUEL`: Tamarin's autoprover bounds no proof's depth (the benchmark gives it no
  `--bound`), so the time limit is the bound.
* The lemmas on `KU` or `KD` are named in `restating_non_redundant`, Tamarin's reading of them.
* `tamalean.timing "json"`: each command logs its outcome and time, which scripts/run_lean.py
  reads (from the file it names with `-Dtamalean.timingFile=…`).

The modules are not committed: they are a function of the manifest and the model files, and
scripts/run_lean.py runs this generator first.  A model in cache/ (not redistributable) gets its
module where cache/ is fetched, and is skipped with a note otherwise.

Models of observational equivalence (diff models) are out of the Lean side's scope.  Nothing
imports the generated modules (Bench.lean imports the harness only), so one that fails never
breaks `lake build`; scripts/run_lean.py runs each one on its own.

  python3 -I scripts/gen_lean.py           # write every module (and remove stale ones)
  python3 -I scripts/gen_lean.py --check   # fail if a module differs from what this writes
"""

import argparse
import os
import re
import sys
import textwrap

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I leaves the script's dir out
import benchlib  # noqa: E402
import guidance  # noqa: E402


strip_comments = guidance.strip_comments


THEORY_RE = re.compile(r"\btheory\s+([A-Za-z0-9_]+)")
LEMMA_RE = re.compile(r"(?m)^\s*lemma\s+([A-Za-z0-9_]+)\s*(?:\[[^\]]*\])?\s*:")


def theory_and_lemmas(text):
    t = strip_comments(text)
    # lemma formulas are strings: drop their contents so that nothing in them looks like an item
    t = re.sub(r'"[^"]*"', '""', t)
    m = THEORY_RE.search(t)
    return (m.group(1) if m else None), LEMMA_RE.findall(t)


# The fuel of `certify_theory`: Tamarin's autoprover bounds no proof's depth (unless `--bound`,
# which the benchmark does not give), so the time limit is the bound; 1000 is far deeper than any
# proof a lemma's time limit lets the search reach.
FUEL = 1000


def wrap(text, width=100):
    """`text` in lines of at most `width` characters, a code span `…` never broken."""
    parts = re.split(r"(`[^`]*`)", text)
    held = "".join(p.replace(" ", "\x00") if p.startswith("`") else p for p in parts)
    return [ln.replace("\x00", " ") for ln in
            textwrap.wrap(held, width=width, break_long_words=False, break_on_hyphens=False)]


def lean_name(s):
    return "«" + s + "»"


def module_path(model_id):
    return benchlib.BENCH / f"{model_id}.lean"


def plan(s, x):
    """The model's lemmas in the order of the file, each with its attributes as written, whether
    it is all-traces, and whether it mentions `KU`/`KD`.  Which lemmas Tamalean proves by
    induction, and in which order, is `certify_theory`'s."""
    mp = benchlib.model_path(s, x)
    text = mp.read_text(encoding="utf-8", errors="replace")
    thy, names = theory_and_lemmas(text)
    details = {n: (attrs, at, f) for n, attrs, at, f in guidance.lemmas(text)}
    lemmas = []
    for n in names:
        attrs, at, f = details.get(n, ([], True, ""))
        lemmas.append({"name": n, "attrs": attrs, "all_traces": at,
                       "restated": bool(re.search(r"\bK[UD]\s*\(", f))})
    return thy, lemmas


def render(s, x, skip=(), reader_only=False):
    """The module's text and the lemmas it proves, in the order of the file.  For
    scripts/run_lean.py: `skip` lists lemmas
    that the last command leaves out (`bench_certify_theory … except`, for resuming after a
    lemma stopped at its time limit, or timing some lemmas again), and `reader_only` leaves out
    everything after the reader."""
    mp = benchlib.model_path(s, x)
    mod = module_path(x["id"])
    rel = os.path.relpath(mp, mod.parent)
    thy, lemmas = plan(s, x)
    where = "models" if x["redistributable"] else "cache"
    left_out = list(dict.fromkeys(skip))
    imports = ["Tamalean.Core", "Tamalean.Theories"] + \
        (["Bench.Harness"] if left_out and thy and lemmas and not reader_only else [])
    restated = [l["name"] for l in lemmas if l["restated"]]
    src = f"The model `{where}/{x['id']}/{benchlib.model_entry(x)['dest']}`"
    para = wrap(src + ", read by Tamalean's `.spthy` reader, and its lemmas proved by "
                "`certify_theory` as `tamarin-prover --prove` proves them.  "
                "Generated by `scripts/gen_lean.py` from `models/manifest.toml`; do not edit.")
    lines = [f"import {m}" for m in imports] + [
        "",
        "/-!",
        f"# `{x['id']}`",
        "",
    ] + para + [
        "-/",
        "",
        "set_option maxHeartbeats 0",
        'set_option tamalean.timing "json"',
        "",
        f'tamarin_theory_file "{rel}"'
        + (f" restating_non_redundant [{', '.join(lean_name(n) for n in restated)}]"
           if restated else ""),
    ]
    if thy and lemmas and not reader_only:
        lines.append("")
        if left_out:
            # a copy for scripts/run_lean.py (resuming, timing again), never the module itself
            lines += ["-- " + ln for ln in wrap(
                "Run before, in another process of scripts/run_lean.py: "
                + ", ".join(left_out) + ".", width=97)]
            lines.append(f"bench_certify_theory {lean_name(thy)} {FUEL} except ["
                         + ", ".join(lean_name(n) for n in left_out) + "]")
        else:
            lines.append(f"certify_theory {lean_name(thy)} {FUEL}")
    return "\n".join(lines) + "\n", [l["name"] for l in lemmas]


def generate(check=False, only=None):
    m = benchlib.load_manifest()
    want = {}
    for s, x in benchlib.iter_models(m):
        if not benchlib.lean_in_scope(x):
            continue
        if only and not x["id"].startswith(only):
            continue
        if not benchlib.model_path(s, x).exists():
            print(f"skipped {x['id']}: the model file is missing (scripts/fetch_models.py)",
                  file=sys.stderr)
            continue
        want[module_path(x["id"])] = render(s, x)[0]
    stale = 0
    for p, text in want.items():
        old = p.read_text(encoding="utf-8") if p.exists() else None
        if old != text:
            stale += 1
            if check:
                print(f"stale: {p.relative_to(benchlib.ROOT)}", file=sys.stderr)
            else:
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text, encoding="utf-8")
    removed = 0
    if not only:
        keep = set(want) | {benchlib.BENCH / "Harness.lean"}
        for p in benchlib.BENCH.rglob("*.lean"):
            if p not in keep:
                removed += 1
                if not check:
                    p.unlink()
    print(f"{len(want)} modules, {stale} {'stale' if check else 'written'}, "
          f"{removed} {'extra' if check else 'removed'}", file=sys.stderr)
    return 0 if not check or (stale == 0 and removed == 0) else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--only")
    a = ap.parse_args()
    sys.exit(generate(a.check, a.only))


if __name__ == "__main__":
    main()
