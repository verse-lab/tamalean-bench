#!/usr/bin/env python3
"""Sets the Lean toolchain and the packages Tamalean brings (Mathlib and its dependencies) to the
ones the `tamalean` submodule pins, so the benchmark builds Tamalean as Tamalean's CI does.

  python3 -I scripts/sync_pins.py           # update lean-toolchain and lake-manifest.json
  python3 -I scripts/sync_pins.py --check   # fail where they differ, change nothing
"""

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def synced(text, theirs):
    """`lake-manifest.json`'s text with each inherited package's `rev` and `inputRev` taken from
    `theirs` (name → package), its layout kept."""
    def one(m):
        p = json.loads(m.group(0))
        if p["type"] == "path":
            return m.group(0)
        t = theirs[p["name"]]
        s = re.sub(r'"rev": "[^"]*"', f'"rev": "{t["rev"]}"', m.group(0))
        return re.sub(r'"inputRev": (null|"[^"]*")', f'"inputRev": {json.dumps(t["inputRev"])}', s)
    return re.sub(r"\{[^{}]*\}", one, text)  # a package is an object without nested ones


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="fail where the pins differ")
    a = ap.parse_args()
    sub = ROOT / "tamalean"
    theirs = {p["name"]: p for p in
              json.loads((sub / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]}
    manifest = ROOT / "lake-manifest.json"
    text = manifest.read_text(encoding="utf-8")
    ours = {p["name"] for p in json.loads(text)["packages"] if p["type"] != "path"}
    if ours != set(theirs):
        sys.exit(f"scripts/sync_pins.py: the packages differ from the submodule's "
                 f"({sorted(ours ^ set(theirs))}): run `lake update`")
    files = {ROOT / "lean-toolchain": (sub / "lean-toolchain").read_text(encoding="utf-8"),
             manifest: synced(text, theirs)}
    changed = [f.name for f, new in files.items() if f.read_text(encoding="utf-8") != new]
    if a.check:
        if changed:
            sys.exit("scripts/sync_pins.py: not the submodule's pins: " + ", ".join(changed))
        return
    for f, new in files.items():
        f.write_text(new, encoding="utf-8")
    print("updated: " + (", ".join(changed) or "nothing"))


if __name__ == "__main__":
    main()
