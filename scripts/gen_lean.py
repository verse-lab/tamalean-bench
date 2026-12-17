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

* **Guidance** (scripts/guidance.py): where some lemma's ranking has a port, the model's
  `DefaultHeuristic` ranks each lemma by its port (`Bench.Guidance.byLemma`); a model where some
  lemma's guidance has no port gets no module.
* **`--auto-sources`**, which Tamalean lacks: where Tamarin generates a sources lemma, the module
  reads the theory Tamarin writes, `Bench/<id>.spthy`, taken as Tamarin's own reading of the
  model; where Tamarin fails, the model is skipped.  `--auto-sources` has Tamarin write them first.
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

  python3 -I scripts/gen_lean.py                  # write every module (and remove stale ones)
  python3 -I scripts/gen_lean.py --auto-sources   # Tamarin's theories first (Tamarin and Maude)
  python3 -I scripts/gen_lean.py --check          # fail if a module differs from what this writes
"""

import argparse
import os
import re
import subprocess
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
    it is all-traces, whether it mentions `KU`/`KD`, and its guidance; the model's guidance
    (`guidance.describe`).  Which lemmas Tamalean proves by induction, and in which order, is
    `certify_theory`'s."""
    info, per, g = guidance.describe(x["id"], benchlib.model_path(s, x), x.get("tamarin_args", []))
    text = info["file"].read_text(encoding="utf-8", errors="replace")
    thy, names = theory_and_lemmas(text)
    details = {n: (attrs, at, f) for n, attrs, at, f in guidance.lemmas(text)}
    lemmas = []
    for n in names:
        attrs, at, f = details.get(n, ([], True, ""))
        q = per.get(n) or {"guidance": "none", "kinds": [], "import": None, "ranked_by": None,
                           "ranking": "Tamalean's default (Tamarin's s)"}
        lemmas.append({"name": n, "attrs": attrs, "all_traces": at,
                       "restated": bool(re.search(r"\bK[UD]\s*\(", f)),
                       "tamarin_ranking": info["lemmas"].get(n, guidance.DEFAULT),
                       "guidance": q["guidance"], "guidance_kinds": q["kinds"],
                       "ranking": q["ranking"], "ranked_by": q["ranked_by"],
                       "import": q["import"]})
    return thy, lemmas, info, g


def reused_lists(lemmas):
    """Per lemma of `plan`, the lemmas its proof reuses, as the reader lists them
    (`NAME.Lemmas.l.reused`): the earlier all-traces `[reuse]` lemmas, only the `[sources]` ones for
    a `[sources]` lemma, less those `hide_lemma=…` names (`ALL`: all); restated lemmas left out.
    Tamarin's `gatherReusableLemmas` (lib/theory/src/CloseRule.hs)."""
    out, before = {}, []
    for l in lemmas:
        if l["restated"]:
            continue
        hidden = {m.group(1) for a in l["attrs"]
                  for m in [re.match(r"hide_lemma\s*=\s*(\S+)", a)] if m}
        src = "sources" in l["attrs"]
        out[l["name"]] = [b["name"] for b in before
                          if (not src or "sources" in b["attrs"]) and b["name"] not in hidden
                          and "ALL" not in hidden]
        if "reuse" in l["attrs"] and l["all_traces"]:
            before.append(l)
    return out


def ranking_instance(reg, lemmas):
    """The lines of the model's `DefaultHeuristic`: each lemma with a port ranked by it, the
    others by Tamalean's default.  Each port is built once, named by Tamarin's letters."""
    terms = {}
    for l in lemmas:
        if l["ranked_by"]:
            t = l["ranked_by"].replace("REG", reg)
            if t not in terms:
                base = re.sub(r"[^A-Za-z]", "", "".join(guidance.letters(l["tamarin_ranking"]))) or "r"
                name, k = base, 2
                while name in terms.values():
                    name, k = f"{base}{k}", k + 1
                terms[t] = name
    if not terms:
        return []
    rows = [l for l in lemmas if l["ranked_by"]]
    width = max(len(l["name"]) for l in rows) + 4
    out = ["open Tamalean.Core.Refutation in",
           "/-- Each lemma ranked by the port of Tamarin's ranking for it, any other by "
           "Tamalean's default. -/",
           f"instance : DefaultHeuristic {reg} :="]
    for t, name in terms.items():
        what = next(l["ranking"] for l in rows if l["ranked_by"].replace("REG", reg) == t)
        out.append(f"  -- {what}")
        out.append(f"  let {name} := {t}")
    out.append("  ⟨Bench.Guidance.byLemma [")
    for k, l in enumerate(rows):
        sep = "," if k < len(rows) - 1 else "]"
        cell = f'("{l["name"]}", {terms[l["ranked_by"].replace("REG", reg)]}){sep}'
        out.append(f"    {cell:<{width + 8}}-- Tamarin: {l['tamarin_ranking']}")
    out.append(f"    (Heuristic.tamarinSmart {reg})⟩")
    return out


def render(s, x, skip=(), reader_only=False):
    """The module's text and the lemmas it proves, in the order of the file; None where the model
    is skipped (some lemma's guidance has no port).  For scripts/run_lean.py: `skip` lists lemmas
    that the last command leaves out (`bench_certify_theory … except`, for resuming after a
    lemma stopped at its time limit, or timing some lemmas again), and `reader_only` leaves out
    everything after the reader."""
    thy, lemmas, info, g = plan(s, x)
    if g == "not ported":
        return None
    mod = module_path(x["id"])
    rel = os.path.relpath(info["file"], mod.parent)
    where = "models" if x["redistributable"] else "cache"
    left_out = list(dict.fromkeys(skip))
    imports = ["Tamalean.Core", "Tamalean.Theories"] + \
        (["Bench.Harness"] if left_out and thy and lemmas and not reader_only else []) + \
        list(dict.fromkeys(l["import"] for l in lemmas if l["import"] and not reader_only))
    gtext = ("Each lemma is ranked as Tamarin ranks it, by the instance below."
             if any(l["ranked_by"] for l in lemmas) else
             "The model gives Tamarin's search no guidance: every lemma is ranked by Tamalean's "
             "default, Tamarin's smart ranking `s`." if g == "none" else
             "Every lemma is ranked by Tamalean's default, Tamarin's smart ranking `s`.")
    restated = [l["name"] for l in lemmas if l["restated"]]
    src = f"`{where}/{x['id']}/{benchlib.model_entry(x)['dest']}`"
    src = (f"The model {src}" if info["file"] == benchlib.model_path(s, x) else
           f"Tamarin's output for the model {src} with `--auto-sources`")
    para = wrap(src + ", read by Tamalean's `.spthy` reader, and its lemmas proved by "
                "`certify_theory` as `tamarin-prover --prove` proves them.  " + gtext +
                "  Generated by `scripts/gen_lean.py` from `models/manifest.toml`; do not edit.")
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
        reg = f"{lean_name(thy)}.registry"
        inst = ranking_instance(reg, lemmas)
        if inst:
            lines += [""] + inst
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


TAMARIN = os.environ.get("BENCH_TAMARIN", "tamarin-prover")
# the model's flags left out: the proof search's, and those set below
DROP = ("--prove", "--heuristic", "--oraclename", "--quit-on-warning", "--stop-on-trace",
        "--bound", "--oracle-only", "--derivcheck-timeout", "--auto-sources")


def auto_sources(only=None):
    """Has Tamarin write the theory of each model it runs with `--auto-sources` to
    `guidance.tamarin_output`, in the model's directory, without derivation checks (they only
    warn, and may run an oracle), and prints the outcome (`guidance.tamarin_outcome`)."""
    for s, x in benchlib.iter_models(benchlib.load_manifest()):
        mp, out = benchlib.model_path(s, x), guidance.tamarin_output(x["id"])
        if not (benchlib.lean_in_scope(x) and mp.exists() and (not only or x["id"].startswith(only))
                and guidance.read(mp.read_text(encoding="utf-8", errors="replace"),
                                  x.get("tamarin_args", []))["auto_sources"]):
            continue
        out.parent.mkdir(parents=True, exist_ok=True)
        out.unlink(missing_ok=True)
        args = [a for a in x.get("tamarin_args", []) if not a.startswith(DROP)]
        cmd = [TAMARIN, *args, "--derivcheck-timeout=0", "--auto-sources", f"--output={out}",
               mp.name]
        try:
            p = subprocess.run(cmd, cwd=mp.parent, capture_output=True, text=True, timeout=900)
            why = p.returncode and ((p.stderr + p.stdout).strip() or "no output").splitlines()[-1]
        except subprocess.TimeoutExpired:
            why = "more than 900 s"
        if why:
            out.unlink(missing_ok=True)
        print(f"{x['id']}: " + (f"failed ({why})" if why else guidance.tamarin_outcome(x["id"])),
              file=sys.stderr, flush=True)


def generate(check=False, only=None):
    m = benchlib.load_manifest()
    want = {}
    skipped = missing = 0
    for s, x in benchlib.iter_models(m):
        if not benchlib.lean_in_scope(x):
            continue
        if only and not x["id"].startswith(only):
            continue
        if not benchlib.model_path(s, x).exists():
            print(f"not written {x['id']}: the model file is missing (scripts/fetch_models.py)",
                  file=sys.stderr)
            missing += 1
            continue
        r = render(s, x)
        if r is None:
            skipped += 1
            continue
        want[module_path(x["id"])] = r[0]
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
        keep = set(want) | {benchlib.BENCH / "Harness.lean", benchlib.BENCH / "Guidance.lean"}
        for p in benchlib.BENCH.rglob("*.lean"):
            if p not in keep:
                removed += 1
                if not check:
                    p.unlink()
    print(f"{len(want)} modules, {stale} {'stale' if check else 'written'}, "
          f"{removed} {'extra' if check else 'removed'}; {skipped} models skipped "
          f"({guidance.SKIPPED}), {missing} not written (model file missing)", file=sys.stderr)
    return 0 if not check or (stale == 0 and removed == 0) else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--auto-sources", action="store_true")
    ap.add_argument("--only")
    a = ap.parse_args()
    if a.auto_sources:
        auto_sources(a.only)
    sys.exit(generate(a.check, a.only))


if __name__ == "__main__":
    main()
