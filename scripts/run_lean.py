#!/usr/bin/env python3
"""Run the Lean side: each generated module Bench/<id>.lean on its own, with `lake lean`.

`lake lean` loads Tamalean's precompiled engine, so `certify`'s search runs as native code (plain
`lake env lean` would interpret it).  A module is plain Tamalean (scripts/gen_lean.py): the model
read by `tamarin_theory_file`, and its lemmas proved by `certify_theory NAME 1000`, as
`tamarin-prover --prove` proves them, under `tamalean.timing "json"`.  The runner names a file
for the timing lines (`-Dtamalean.timingFile=runs/lean/<id>.timing.jsonl`), which Tamalean writes
as each command starts and ends, and records in results/tamalean/<id>.json what they say: whether
the reader accepted the model (and its error when it did not), and per lemma the outcome of
`certify` and its time, the kernel's check included:

* `proved`: the lemma is proved (for an exists-trace lemma: a trace satisfies it), checked by
  Lean's kernel;
* `attack found`: an all-traces lemma is false: certify found a trace that violates it, which
  the kernel checked;
* `no trace`: an exists-trace lemma is false: certify proved that no trace satisfies it;
* `no verdict`: certify stopped without either (the first line of its report is kept);
* `timeout`: the lemma reached its limit;
* `rejected`: the reader rejected the model, so no lemma was stated.

The table the `[sources]` lemmas refine is listed under `sources` (`made` or `failed`, with its
time).  As in Tamarin, a lemma reuses the `[reuse]` lemmas before it whatever became of their
proofs (`certify_theory`: a failed proof is a failed theorem, which Lean declares with `sorry`).

A lemma that runs past the lemma limit (600 s by default) is stopped, and the model runs again
for the lemmas after it, as long as the model limit (1800 s) allows: in a copy of the module,
`Bench/<id>__resume.lean`, whose last command is `bench_certify_theory NAME 1000 except [...]`
(Bench/Harness.lean) with the lemmas already run, which it takes as given where a later lemma
needs them, as Tamarin's `--prove` takes the lemmas it does not prove.

The times are meant to be measured alone on the machine: start the runner through the build
lock, e.g. `env LAKELOCK_EXCLUSIVE=1 zsh lakelock.sh python3 -I scripts/run_lean.py
--measured-alone`; the runner itself then calls `lake` directly.  On a shared machine, BENCH_LOCK
(e.g. `zsh lakelock.sh`) makes each `lake` call take a build slot of its own instead; the time
spent waiting for the slot and loading the imports is not counted.

  python3 -I scripts/run_lean.py                    # every in-scope model
  python3 -I scripts/run_lean.py --only tamigloo/   # some
  python3 -I scripts/run_lean.py --accepted         # only models the reader accepted last time
  python3 -I scripts/run_lean.py --quick --out quick-results   # the quick set (CI), apart from
  python3 -I scripts/quick_set.py --check quick-results        # results/, then its check

Each model runs once, as Tamarin runs it (the setting "the model's guidance", the README): the
runner first writes the model's module (scripts/gen_lean.py), with fuel 1000, so that the time
limit is the bound.  A model where some lemma's guidance has no port is not run; its result says
`skipped`, with those lemmas (`unported`).

Every result records the code it was measured with: `tamalean_commit` and `bench_commit` (full
shas), `tamalean_dirty` and `bench_dirty` (whether the worktree had changes; results/ left out),
and the Lean toolchain.
"""

import argparse
import datetime as dt
import json
import os
import re
import shlex
import signal
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I leaves the script's dir out
import benchlib  # noqa: E402
import gen_lean  # noqa: E402
import guidance  # noqa: E402

LAKE = os.environ.get("BENCH_LAKE", "lake")


def scrub(text):
    """The text without this checkout's absolute path (results are committed)."""
    return text.replace(str(benchlib.ROOT) + os.sep, "") if isinstance(text, str) else text


REJECT_PATTERNS = [
    (r"restrictions are not supported", "restrictions"),
    (r"proof-search heuristics and tactics are not supported", "`heuristic:` or `tactic:`"),
    (r"preprocessor directives", "preprocessor (#ifdef, #include)"),
    (r"processes \(SAPIC\) are not supported", "processes (SAPIC+)"),
    (r"observational equivalence", "observational equivalence"),
    (r"predicates are not supported", "predicates"),
    (r"macros are not supported", "macros"),
    (r"`options:` is not supported", "`options:`"),
    (r"`export` is not supported", "`export`"),
    (r"`configuration:` is not supported", "`configuration:`"),
    (r"unsupported builtin `([^`]+)`", "unsupported builtin: {0}"),
    (r"function attributes", "function attributes ([private], [destructor])"),
    (r"equation attributes", "equation attributes ([convergent])"),
    (r"unsupported lemma attribute `([^`]+)`", "lemma attribute: {0}"),
    (r"last\(", "last(#i)"),
    (r"subterm", "the subterm relation"),
    (r"nat sort|natural-numbers|`%", "natural numbers"),
    (r"fresh constant", "fresh constants (~'n')"),
    (r"is not bound", "an unbound variable in a lemma"),
    (r"the reducible function symbol", "a reducible symbol (destructor) in a lemma"),
    (r"refers to the action", "an action no rule has, in a lemma"),
    (r"has arity", "an action used with another arity"),
    (r"`K` takes one argument|`!K` is not an action|only the", "attacker facts in a lemma"),
]


EXTRA_PATTERNS = [
    (r"applies the destructor", "a protocol rule applies a destructor"),
    (r"unterminated public name", "lexer: an unterminated public name (a quote, here always in a `tactic:` block)"),
    (r"expected the theory's name, found `\d", "a theory name that starts with a digit"),
    (r"unexpected `([^`]+)`: expected an item", "unsupported item `{0}`"),
]


def rejection_reason(err):
    """The reason the reader gives, as a short label shared by every model with that reason."""
    for pat, label in REJECT_PATTERNS + EXTRA_PATTERNS:
        mm = re.search(pat, err)
        if mm:
            return label.format(*mm.groups()) if mm.groups() else label
    mm = re.search(r"tamarin_theory(?:_file)?: (.*)", err)
    if mm:
        msg = mm.group(1)
        msg = re.sub(r"`[^`]*`", "`…`", msg)          # names differ from model to model
        msg = re.split(r"[;(:]", msg)[0].strip()
        return "frontend: " + msg[:120]
    first = err.strip().splitlines()[0] if err.strip() else "no message"
    return "other: " + re.sub(r"^.*?error:\s*", "", first)[:90]


SETTING = "the model's guidance"  # the one setting: as Tamarin runs the model (README)
LOCK = os.environ.get("BENCH_LOCK", "")  # e.g. "zsh /path/to/lakelock.sh": one slot per module


def timing_lines(path, seen):
    """The JSON lines of the timing file `path` after the first `seen`, and the new count.  A
    last line without its newline is still being written: it is read the next time."""
    if not path.exists():
        return [], seen
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()
    if text and not text.endswith("\n"):
        lines = lines[:-1]
    out = []
    for ln in lines[seen:]:
        try:
            out.append({k: scrub(v) for k, v in json.loads(ln).items()})
        except ValueError:
            continue
    return out, len(lines)


def lemma_of(ev):
    """The lemma a `certify` line is about: its `lemma`, else the last part of its name."""
    return ev.get("lemma") or ev.get("name", "").split(".")[-1]


def what(ev):
    """What a timing line is about: the reader, the table, or a lemma's name."""
    c = ev.get("command")
    if c == "tamarin_theory_file":
        return "the reader"
    if c == "source_table":
        return "the table"
    return lemma_of(ev)


def run_module(module, limit_lemma, limit_left, log_path, timing_path, startup_limit=3600.0,
               options=()):
    """Run `lake lean module` (with Lean's `options`, `-Dname=value` each), with Tamalean's timing
    lines appended to `timing_path` as each command starts and ends (Lake passes a module's output
    on only at its end), and follow them.  The model's clock starts when the reader starts, so that
    waiting for the build lock or loading the imports is not counted; reading the model counts
    against the model limit, each lemma against the lemma limit.  Returns (the timing lines that
    end a command, the lemma stopped at its limit (or "the reader", "the table") or None, what
    was running when the model limit was reached or None, exit code, tail of the output, wall
    time on the model's clock)."""
    cmd = [LAKE, "lean", str(module.relative_to(benchlib.ROOT)), "--",
           f"-Dtamalean.timingFile={timing_path}"] + list(options)
    if LOCK:
        cmd = shlex.split(LOCK) + cmd
    if timing_path.exists():
        timing_path.unlink()
    t_start = time.monotonic()
    with open(log_path, "ab") as logf:
        p = subprocess.Popen(cmd, cwd=benchlib.ROOT, stdout=logf, stderr=subprocess.STDOUT,
                             start_new_session=True)
        done_lines, seen = [], 0
        current, started = None, None
        stopped, model_out = None, False
        t0 = None  # the model's clock
        while True:
            finished = p.poll() is not None
            new, seen = timing_lines(timing_path, seen)
            for ev in new:
                if ev.get("event") == "start":
                    current, started = what(ev), time.monotonic()
                    if ev.get("command") == "tamarin_theory_file" and t0 is None:
                        t0 = started
                elif "outcome" in ev:
                    done_lines.append(ev)
                    current = None
            if finished:
                break
            now = time.monotonic()
            if current and now - started > limit_lemma:
                stopped = current
            if t0 is not None and now - t0 > limit_left:
                model_out = True
            if t0 is None and now - t_start > startup_limit:
                model_out = True
            if stopped or model_out:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                p.wait()
                break
            time.sleep(0.5)
    end = time.monotonic()
    tail = log_path.read_text(encoding="utf-8", errors="replace").splitlines()[-200:]
    wall = end - (t0 if t0 is not None else t_start)
    return done_lines, stopped, (current if model_out else None), p.returncode, tail, wall


def module_errors(module, text, log_path):
    """The errors the module logged between the reader and its last command: those of the
    instance with the port of the model's guidance, without which the lemmas run unguided."""
    last = len(text.rstrip("\n").splitlines())
    rel = str(module.relative_to(benchlib.ROOT))
    reader = next((k + 1 for k, ln in enumerate(text.splitlines())
                   if ln.startswith("tamarin_theory_file ")), 0)
    out = []
    for ln in log_path.read_text(encoding="utf-8", errors="replace").splitlines():
        m = re.match(re.escape(rel) + r":(\d+):\d+: error: (.*)", ln)
        if m and reader < int(m.group(1)) < last:
            out.append(scrub(ln)[:300])
    return out


def result_file(a, mid):
    """Where the model's result goes: results/tamalean/<id>.json, or <--out>/<id>.json."""
    if getattr(a, "out", None):
        return benchlib.Path(a.out).resolve() / f"{mid}.json"
    return benchlib.results_path("tamalean", mid)


def resume_path(mid):
    """The copy of the module for a process that resumes the model: next to the module, so that
    the model's path, relative to the module, is the same."""
    return benchlib.BENCH / f"{mid}__resume.lean"


def reader_entry(ev):
    """The result's `reader` from the reader's timing line."""
    out = {"ok": ev.get("outcome") == "read", "ms": ev.get("ms")}
    if not out["ok"]:
        out["error"] = ev.get("message", "")
        out["reason"] = rejection_reason(ev.get("message", ""))
    return out


def lemma_entry(ev):
    """A lemma's result from its `certify` line."""
    e = {"name": lemma_of(ev), "ms": ev.get("ms"), "outcome": ev.get("outcome")}
    if ev.get("message"):
        e["message"] = ev["message"]
    return e


def run_model(s, x, a, host):
    mid = x["id"]
    module = gen_lean.module_path(mid)
    thy, plan, info, g = gen_lean.plan(s, x)
    base = {"id": mid, "tool": "tamalean", "setting": SETTING, "guidance": g,
            "guidance_kinds": info["kinds"], **a.provenance, "lean_toolchain": a.toolchain,
            "host": host, "date": dt.date.today().isoformat()}
    if g == "not ported":
        # some lemma's guidance has no port: the model is skipped, not even read
        unported = [{"name": l["name"], "tamarin_ranking": l["tamarin_ranking"],
                     "guidance_kinds": l["guidance_kinds"]}
                    for l in plan if l["guidance"] == "not ported"]
        result = dict(base, skipped=guidance.SKIPPED, unported=unported, lemmas=[], reader=None)
        if not unported:
            result["skipped_why"] = ("the theory's ranking has no port, and the reader states no "
                                     "lemma of the file")
        benchlib.write_json(result_file(a, mid), result)
        kinds = sorted({k for l in unported for k in l["guidance_kinds"]} or info["kinds"])
        print(f"[{dt.datetime.now().strftime('%H:%M:%S')}] {mid}: skipped ({guidance.SKIPPED}: "
              f"{', '.join(kinds)})", flush=True)
        return result
    text, lemmas = gen_lean.render(s, x)
    if not module.exists() or module.read_text(encoding="utf-8") != text:
        module.parent.mkdir(parents=True, exist_ok=True)
        module.write_text(text, encoding="utf-8")
    logdir = benchlib.RUNS / "lean"
    logdir.mkdir(parents=True, exist_ok=True)
    stem = benchlib.id_to_filename(mid)
    log_path = logdir / (stem + ".log")
    timing_path = logdir / (stem + ".timing.jsonl")
    if log_path.exists():
        log_path.unlink()
    result = dict(base,
                  tactic=f"certify_theory with fuel {gen_lean.FUEL}: certify on every lemma, as "
                         "tamarin-prover --prove proves the file (the [sources] lemmas by "
                         "induction, the table they refine, the other lemmas by induction for "
                         "[use_induction], each with the lemmas Tamarin reuses); each lemma ranked "
                         "as Tamarin ranks it: by the port of its ranking, or by Tamalean's "
                         "default for Tamarin's default (a model with guidance that has no port "
                         "is skipped)",
                  measured_alone=a.measured_alone,
                  limits={"lemma_s": a.lemma_limit, "model_s": a.model_limit},
                  reader={}, lemmas=[])
    rankings = {l["name"]: {"tamarin_ranking": l["tamarin_ranking"], "guidance": l["guidance"],
                            "ranking": l["ranking"]} for l in plan}
    done = {}
    remaining = list(dict.fromkeys(lemmas))
    budget = float(a.model_limit)
    first = True
    total = 0.0
    while True:
        if first and a.reader_only:
            # a copy of the module that only reads the model
            ptext, _ = gen_lean.render(s, x, reader_only=True)
            path = resume_path(mid)
            path.write_text(ptext, encoding="utf-8")
        elif first:
            path, ptext = module, text
        else:
            if not remaining:
                break
            # a copy of the module whose last command leaves out the lemmas already run
            ptext, _ = gen_lean.render(s, x, skip=[n for n in lemmas if n in done])
            path = resume_path(mid)
            path.write_text(ptext, encoding="utf-8")
        try:
            lines, stopped, model_cut, rc, tail, wall = run_module(
                path, a.lemma_limit, budget, log_path, timing_path)
        finally:
            if path != module and path.exists():
                path.unlink()
        budget -= wall
        total += wall
        for ev in lines:
            c = ev.get("command")
            if c == "tamarin_theory_file":
                if first:
                    result["reader"] = reader_entry(ev)
            elif c == "source_table":
                # the table the [sources] lemmas refine, once per process
                result.setdefault("sources", []).append(
                    {"ok": ev.get("outcome") == "made", "ms": ev.get("ms"),
                     **({"error": ev["message"]} if ev.get("message") else {})})
            elif c in ("certify", "certify_all_traces"):
                e = lemma_entry(ev)
                if e["name"] in remaining:
                    done[e["name"]] = e
        if first and not a.reader_only:
            errs = module_errors(path, ptext, log_path)
            if errs:
                result["module_errors"] = errs
                print(f"{mid}: the module logged errors before its last command (the port of "
                      f"its guidance?): {errs[0]}", file=sys.stderr)
        if first and not result["reader"]:
            # the module stopped before the reader reported: a build or import failure
            result["reader"] = {"ok": False, "error": scrub("\n".join(tail[-30:])[-3000:]),
                                "reason": "the module did not run (see error)"}
        first = False
        if stopped == "the reader":
            result["reader"] = {"ok": False, "reason": "reading the model reached the lemma limit",
                                "error": f"reading the model took more than {a.lemma_limit} s"}
        elif stopped == "the table":
            result.setdefault("sources", []).append(
                {"ok": False, "ms": int(a.lemma_limit * 1000),
                 "error": f"the table took more than {a.lemma_limit} s"})
        elif stopped:
            done[stopped] = {"name": stopped, "outcome": "timeout",
                             "ms": int(a.lemma_limit * 1000)}
        if model_cut == "the reader":
            result["reader"] = {"ok": False, "reason": "the reader did not finish within the model limit",
                                "error": f"reading the model took more than {a.model_limit} s"}
        elif model_cut and model_cut != "the table":
            done[model_cut] = {"name": model_cut, "outcome": "timeout", "ms": None,
                               "message": "the model limit was reached during this lemma"}
        remaining = [l for l in remaining if l not in done]
        if not result["reader"].get("ok") or a.reader_only:
            break
        # resume only after a lemma stopped at its limit, within the model's limit
        if not stopped or stopped == "the table" or budget < 1:
            break
    for l in lemmas:
        if l in done:
            result["lemmas"].append(done[l])
        elif not result["reader"].get("ok"):
            result["lemmas"].append({"name": l, "outcome": "rejected"})
        else:
            result["lemmas"].append({"name": l, "outcome": "not run",
                                     "message": "only the reader ran" if a.reader_only else
                                     "the model limit was reached first"
                                     if budget < 1 else "the module stopped before this lemma"})
    for e in result["lemmas"]:
        e.update(rankings.get(e["name"], {}))
    order = {l["name"]: k for k, l in enumerate(plan)}
    result["lemmas"] = sorted(result["lemmas"], key=lambda e: order.get(e["name"], 0))
    result["total_wall_s"] = round(total, 2)
    benchlib.write_json(result_file(a, mid), result)
    c = {}
    for l in result["lemmas"]:
        c[l["outcome"]] = c.get(l["outcome"], 0) + 1
    status = ("rejected: " + result["reader"].get("reason", "")) if not result["reader"].get("ok") \
        else ", ".join(f"{v} {k}" for k, v in sorted(c.items())) or "no lemmas"
    print(f"[{dt.datetime.now().strftime('%H:%M:%S')}] {mid}: {status} ({total:.1f} s)", flush=True)
    return result


def retime_model(s, x, a):
    """Run again, to time them alone on the machine, the lemmas of an accepted model that ended
    with a verdict (proved, attack found, no trace), and record their new times (and outcomes).
    The others are left out (`bench_certify_theory … except`), taken as given where a lemma
    needs them.  A lemma without a verdict keeps the time of the shared run: it is the time
    certify took to give up, and timing it alone would hold the whole machine for little."""
    mid = x["id"]
    r = benchlib.load_result("tamalean", mid)
    if not r or not (r.get("reader") or {}).get("ok"):
        return None
    if r.get("setting") != SETTING:
        print(f"skipped {mid}: its result is of the setting {r.get('setting')!r}, which the "
              "modules no longer run", file=sys.stderr)
        return None
    names = [l["name"] for l in r["lemmas"]
             if l.get("outcome") in ("proved", "attack found", "no trace")]
    if not names:
        return None
    others = [l["name"] for l in gen_lean.plan(s, x)[1] if l["name"] not in names]
    text, _ = gen_lean.render(s, x, skip=others)
    path = resume_path(mid)
    path.write_text(text, encoding="utf-8")
    logdir = benchlib.RUNS / "lean"
    logdir.mkdir(parents=True, exist_ok=True)
    log_path = logdir / (benchlib.id_to_filename(mid) + ".retime.log")
    timing_path = logdir / (benchlib.id_to_filename(mid) + ".retime.timing.jsonl")
    if log_path.exists():
        log_path.unlink()
    by = {l["name"]: l for l in r["lemmas"]}
    try:
        lines, stopped, model_cut, rc, tail, wall = run_module(
            path, a.lemma_limit, a.model_limit, log_path, timing_path)
    finally:
        path.unlink()
    for ev in lines:
        c = ev.get("command")
        if c == "tamarin_theory_file" and ev.get("outcome") == "read":
            r["reader"]["ms"] = ev["ms"]
            r["reader"]["measured_alone"] = a.measured_alone
        elif c in ("certify", "certify_all_traces") and lemma_of(ev) in names:
            l = by[lemma_of(ev)]
            e = lemma_entry(ev)
            l["ms"], l["outcome"] = e["ms"], e["outcome"]
            if "message" in e:
                l["message"] = e["message"]
            else:
                l.pop("message", None)
            l["measured_alone"] = a.measured_alone
    if stopped and stopped in by:
        by[stopped].update(outcome="timeout", ms=int(a.lemma_limit * 1000),
                           measured_alone=a.measured_alone)
    r["measured_alone"] = a.measured_alone and all(
        l.get("measured_alone") for l in r["lemmas"]
        if l["outcome"] in ("proved", "attack found", "no trace"))
    r["retimed"] = dt.date.today().isoformat()
    r["retimed_with"] = a.provenance
    benchlib.write_json(benchlib.results_path("tamalean", mid), r)
    print(f"[{dt.datetime.now().strftime('%H:%M:%S')}] {mid}: retimed {len(names)} lemmas "
          f"({wall:.1f} s)", flush=True)
    return r


def reclassify():
    """Recompute the rejection reasons of the results from the reader's stored errors.  The
    lemmas' outcomes are Tamalean's own (`tamalean.timing`), and are kept."""
    n = 0
    for p in sorted((benchlib.RESULTS / "tamalean").rglob("*.json")):
        r = json.loads(p.read_text(encoding="utf-8"))
        rd = (r.get("reader") or {})
        if not rd.get("ok") and rd.get("error"):
            rd["reason"] = rejection_reason(rd["error"])
        benchlib.write_json(p, r)
        n += 1
    print(f"{n} results reclassified", file=sys.stderr)


def host_description():
    import run_tamarin
    return run_tamarin.host_description()


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--only", action="append", help="only ids starting with this (repeatable)")
    ap.add_argument("--exact", action="store_true", help="--only names whole ids, not prefixes")
    ap.add_argument("--quick", action="store_true",
                    help="only the models of the quick set, models/quick-set.txt (scripts/quick_set.py)")
    ap.add_argument("--out", help="write the results to OUT/<id>.json instead of results/tamalean/ "
                                  "(the quick check compares them with the committed ones)")
    ap.add_argument("--accepted", action="store_true",
                    help="only models whose last result says the reader accepted them")
    ap.add_argument("--missing", action="store_true", help="only models without a result")
    ap.add_argument("--lemma-limit", type=int, default=600)
    ap.add_argument("--model-limit", type=int, default=1800)
    ap.add_argument("--measured-alone", action="store_true",
                    help="record that the run had the machine to itself (an exclusive lock)")
    ap.add_argument("--no-build", action="store_true", help="do not build Bench.Harness and Guidance first")
    ap.add_argument("--reader-only", action="store_true",
                    help="only read each model (no certify): the reader's verdict, quickly")
    ap.add_argument("--retime", action="store_true",
                    help="run again the lemmas of accepted models that ended with a verdict, to "
                         "time them (start it with an exclusive lock and --measured-alone)")
    ap.add_argument("--reclassify", action="store_true",
                    help="recompute the rejection reasons of the results from the reader's "
                         "stored errors, and run nothing")
    ap.add_argument("--shard", help="I/N: run only the I-th of N equal shares of the models (CI)")
    ap.add_argument("--total-limit", type=float,
                    help="stop starting models after this many seconds (CI); the rest are skipped")
    a = ap.parse_args()
    if a.reclassify:
        reclassify()
        return
    a.provenance = benchlib.run_provenance()
    a.toolchain = (benchlib.ROOT / "lean-toolchain").read_text().strip()
    gen_lean.generate()
    if not a.no_build:
        targets = ["Bench.Harness", "Guidance"]
        b = subprocess.run((shlex.split(LOCK) if LOCK else []) + [LAKE, "build"] + targets,
                           cwd=benchlib.ROOT)
        if b.returncode:
            sys.exit(f"lake build {' '.join(targets)} failed")
    m = benchlib.load_manifest()
    host = host_description()
    if a.out and (a.retime or a.reclassify):
        sys.exit("--out writes new results; --retime and --reclassify work on results/tamalean/")
    quick = set()
    if a.quick:
        import quick_set
        quick = set(quick_set.load())
    todo = []
    for s, x in benchlib.iter_models(m):
        if not benchlib.lean_in_scope(x):
            continue
        if a.quick and x["id"] not in quick:
            continue
        if a.only and not any(x["id"] == o if a.exact else x["id"].startswith(o)
                              for o in a.only):
            continue
        if not benchlib.model_path(s, x).exists():
            print(f"skipped {x['id']}: the model file is missing", file=sys.stderr)
            continue
        pf = result_file(a, x["id"])
        prev = json.loads(pf.read_text(encoding="utf-8")) if pf.exists() else None
        if a.missing and prev:
            continue
        if a.accepted and not (prev and (prev.get("reader") or {}).get("ok")):
            continue
        todo.append((s, x))
    if a.shard:
        i, n = (int(v) for v in a.shard.split("/"))
        todo = [t for k, t in enumerate(todo) if k % n == i - 1]
    print(f"{len(todo)} models", file=sys.stderr)
    t0 = time.monotonic()
    for k, (s, x) in enumerate(todo):
        if a.total_limit and time.monotonic() - t0 > a.total_limit:
            print(f"the total limit was reached: {len(todo) - k} models not run", file=sys.stderr)
            break
        try:
            if a.retime:
                retime_model(s, x, a)
            else:
                run_model(s, x, a, host)
        except Exception as e:
            print(f"{x['id']}: runner error: {e!r}", file=sys.stderr)


if __name__ == "__main__":
    main()
