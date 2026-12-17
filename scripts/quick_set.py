#!/usr/bin/env python3
"""The quick set: a few models that CI runs on every push and pull request (the job "Quick
models"), while every model runs nightly.  The list is models/quick-set.txt, one id per line.

  python3 -I scripts/quick_set.py --select                  # choose the list from results/tamalean/
  python3 -I scripts/quick_set.py --select --results DIR    # … from DIR (e.g. a nightly's results)
  python3 -I scripts/quick_set.py --check DIR               # compare DIR's results with the committed ones
  python3 -I scripts/quick_set.py --ids                     # print the list

**Selection** (`--select`).  The candidates are the models in the repository (the quick job fetches
nothing) that the Lean side runs and that ended well within the limits: the reader rejects them,
or every lemma ended with a verdict, in at most `MODEL_CAP` seconds in all.  On a runner a
candidate costs `FACTOR` times its time in the results, plus `STARTUP`.  The selection takes the
cheapest candidate for each of `FEATURES`, then the cheapest others whose lemmas run while the
total stays within `BUDGET`.

**Check** (`--check DIR`).  For each model of the list, DIR/<id>.json (a run with `run_lean.py
--quick --out DIR`) against the committed results/tamalean/<id>.json.  A regression is: the
committed result says the reader accepted the model, and it does not now; or a lemma the committed
result records as `proved`, `attack found` or `no trace` ends otherwise now.  Each regression is
printed with the model and the lemma, and the exit code is 1.  Times are not compared.  A model
now skipped (some lemma's guidance has no port) is noted, not counted.
"""

import argparse
import datetime as dt
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I leaves the script's dir out
import benchlib  # noqa: E402
import gen_lean  # noqa: E402
import guidance  # noqa: E402

LIST = benchlib.ROOT / "models" / "quick-set.txt"
VERDICTS = ("proved", "attack found", "no trace")
BUDGET = 900.0    # seconds on a GitHub runner, for the whole quick set
FACTOR = 2.5      # a GitHub runner against the machine the results come from
STARTUP = 30.0    # seconds on a runner to start `lake lean` and load the imports, per model
MODEL_CAP = 60.0  # seconds (in the results) a candidate may take in all
FEATURES = ["proved", "attack found", "no trace", "induction", "sources refinement", "reuse",
            "guidance with a port", "the reader rejects"]


def load():
    """The ids of the quick set, in order."""
    if not LIST.exists():
        return []
    return [ln.split("#")[0].strip() for ln in LIST.read_text(encoding="utf-8").splitlines()
            if ln.split("#")[0].strip()]


def candidate(s, x, r):
    """`(seconds in the results, features)` of a model that may join the quick set, or None."""
    p = benchlib.model_path(s, x)
    # only models in the repository: the quick job fetches nothing
    if (not benchlib.lean_in_scope(x) or not x.get("redistributable") or not p.exists() or not r
            or r.get("skipped") or r.get("excluded")):
        return None
    _, lemmas, _, g = gen_lean.plan(s, x)
    if g == "not ported":
        return None
    rd = r.get("reader") or {}
    if not rd.get("ok"):
        if rd.get("ms") is None or g != "none":
            return None
        return rd["ms"] / 1000, {"the reader rejects"}
    run = [l for l in r.get("lemmas", []) if not l.get("excluded")]
    if not run or any(l.get("outcome") not in VERDICTS for l in run):
        return None
    secs = (rd.get("ms") or 0) / 1000 + sum(l.get("ms") or 0 for l in run) / 1000
    secs += sum(s_.get("ms") or 0 for s_ in r.get("sources", [])) / 1000
    if secs > MODEL_CAP:
        return None
    f = {l["outcome"] for l in run}
    names = {l["name"] for l in run}
    plan = {l["name"]: l for l in lemmas}

    def has(n, *attrs):
        """The lemma `n` is all-traces and has one of the attributes (as the file writes it)."""
        q = plan.get(n, {})
        return q.get("all_traces", True) and any(a in q.get("attrs", []) for a in attrs)
    # certify_theory proves these by induction: [sources] (or the old [typing]), [use_induction]
    if any(has(n, "sources", "typing", "use_induction") for n in names):
        f.add("induction")
    if any(has(n, "sources", "typing") for n in names) and r.get("sources"):
        f.add("sources refinement")
    if any("reuse" in plan.get(n, {}).get("attrs", []) for n in names) and len(names) > 1:
        f.add("reuse")
    if g == "ported":
        f.add("guidance with a port")
    return secs, f


def where(results_dir):
    """The results' directory as the list's header names it: relative to the repository, or by
    its name alone (no local path in a committed file)."""
    p = Path(results_dir).resolve()
    return str(p.relative_to(benchlib.ROOT)) if p.is_relative_to(benchlib.ROOT) else \
        f"the results in a directory `{p.name}/`"


def select(results_dir):
    m = benchlib.load_manifest()
    cands = {}
    for s, x in benchlib.iter_models(m):
        f = Path(results_dir) / f"{x['id']}.json"
        r = json.loads(f.read_text(encoding="utf-8")) if f.exists() else None
        c = candidate(s, x, r)
        if c:
            cands[x["id"]] = c
    cost = {i: secs * FACTOR + STARTUP for i, (secs, _) in cands.items()}
    chosen, total = [], 0.0
    for feat in FEATURES:
        if any(feat in cands[i][1] for i in chosen):
            continue
        have = sorted((cost[i], i) for i, (_, f) in cands.items() if feat in f)
        if have and total + have[0][0] <= BUDGET:
            chosen.append(have[0][1])
            total += have[0][0]
    # then the cheapest models whose lemmas run (one rejected model is enough)
    for c, i in sorted((cost[i], i) for i in cands):
        if "the reader rejects" in cands[i][1]:
            continue
        if i not in chosen and total + c <= BUDGET:
            chosen.append(i)
            total += c
    lines = [
        "# The quick set: the models CI runs on every push and pull request (job \"Quick models\");",
        "# every model runs nightly.  Generated by `python3 -I scripts/quick_set.py --select`",
        f"# from {where(results_dir)}"
        f" on {dt.date.today().isoformat()}: {len(chosen)} of {len(cands)} candidates, an estimated",
        f"# {total / 60:.1f} min on a GitHub runner ({FACTOR}x the results' times + {STARTUP:.0f} s per "
        "model).",
        "# id  # features; seconds in the results",
    ]
    for i in chosen:
        secs, f = cands[i]
        lines.append(f"{i}  # {', '.join(x for x in FEATURES if x in f)}; {secs:.1f} s")
    LIST.write_text("\n".join(lines) + "\n", encoding="utf-8")
    missing = [f for f in FEATURES if not any(f in cands[i][1] for i in chosen)]
    print(f"wrote {LIST.relative_to(benchlib.ROOT)}: {len(chosen)} models, about "
          f"{total / 60:.1f} min on a runner" + (f"; no candidate for: {', '.join(missing)}"
                                                if missing else ""), file=sys.stderr)


def check(run_dir):
    regressions, notes = [], []
    for i in load():
        new_f = Path(run_dir) / f"{i}.json"
        base = benchlib.load_result("tamalean", i)
        if not new_f.exists():
            regressions.append(f"{i}: no result in {run_dir}")
            continue
        new = json.loads(new_f.read_text(encoding="utf-8"))
        if new.get("skipped") or new.get("excluded"):
            notes.append(f"{i}: now skipped ({guidance.SKIPPED})")
            continue
        if not base:
            notes.append(f"{i}: no committed result to compare with")
            continue
        b_ok, n_ok = (base.get("reader") or {}).get("ok"), (new.get("reader") or {}).get("ok")
        if b_ok and not n_ok:
            regressions.append(f"{i}: the reader accepted the model, and now rejects it: "
                               f"{(new.get('reader') or {}).get('reason') or (new.get('reader') or {}).get('error', '')[:200]}")
            continue
        now = {l["name"]: l for l in new.get("lemmas", [])}
        for l in base.get("lemmas", []):
            if l.get("outcome") not in VERDICTS:
                continue
            n = now.get(l["name"])
            if n is None:
                regressions.append(f"{i}: lemma {l['name']}: was {l['outcome']}, now has no result")
            elif n.get("outcome") != l["outcome"]:
                why = f" ({n['message'][:160]})" if n.get("message") else ""
                regressions.append(f"{i}: lemma {l['name']}: was {l['outcome']}, now "
                                   f"{n.get('outcome')}{why}")
    for n in notes:
        print("note: " + n)
    for r in regressions:
        print("REGRESSION: " + r)
    print(f"{len(load())} models checked, {len(regressions)} regressions")
    return 1 if regressions else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--select", action="store_true", help="regenerate models/quick-set.txt")
    g.add_argument("--check", metavar="DIR", help="compare DIR's results with the committed ones")
    g.add_argument("--ids", action="store_true", help="print the ids of the quick set")
    ap.add_argument("--results", default=str(benchlib.RESULTS / "tamalean"),
                    help="the results --select reads (default: results/tamalean)")
    a = ap.parse_args()
    if a.select:
        select(a.results)
    elif a.check:
        sys.exit(check(a.check))
    else:
        print("\n".join(load()))


if __name__ == "__main__":
    main()
