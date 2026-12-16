#!/usr/bin/env python3
"""The quick set: a few models that CI runs on every push and pull request (the job "Quick
models"), while every model runs nightly.  The list is models/quick-set.txt, one id per line.

  python3 -I scripts/quick_set.py --check DIR               # compare DIR's results with the committed ones
  python3 -I scripts/quick_set.py --ids                     # print the list

**Check** (`--check DIR`).  For each model of the list, DIR/<id>.json (a run with `run_lean.py
--quick --out DIR`) against the committed results/tamalean/<id>.json.  A regression is: the
committed result says the reader accepted the model, and it does not now; or a lemma the committed
result records as `proved`, `attack found` or `no trace` ends otherwise now.  Each regression is
printed with the model and the lemma, and the exit code is 1.  Times are not compared.  A model
now skipped (some lemma's guidance has no port) is noted, not counted.
"""

import argparse
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I leaves the script's dir out
import benchlib  # noqa: E402
import guidance  # noqa: E402

LIST = benchlib.ROOT / "models" / "quick-set.txt"
VERDICTS = ("proved", "attack found", "no trace")


def load():
    """The ids of the quick set, in order."""
    if not LIST.exists():
        return []
    return [ln.split("#")[0].strip() for ln in LIST.read_text(encoding="utf-8").splitlines()
            if ln.split("#")[0].strip()]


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
    g.add_argument("--check", metavar="DIR", help="compare DIR's results with the committed ones")
    g.add_argument("--ids", action="store_true", help="print the ids of the quick set")
    a = ap.parse_args()
    if a.check:
        sys.exit(check(a.check))
    else:
        print("\n".join(load()))


if __name__ == "__main__":
    main()
