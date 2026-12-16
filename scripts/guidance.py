#!/usr/bin/env python3
"""The guidance a model gives Tamarin's proof search.

Tamarin's autoprover ranks the goals of a lemma (`selectHeuristic`,
lib/theory/src/Theory/Proof.hs; `getProofContext`, lib/theory/src/ClosedTheory.hs) by the first
of:

1. the command line's `--heuristic=…` (the model's `tamarin_args`), which overrides the rest;
2. the lemma's first `heuristic=…` attribute;
3. the theory's `heuristic:` line;
4. the default, `s` (Tamarin's smart ranking, `defaultRankings`,
   lib/theory/src/Theory/Constraint/System.hs).

A ranking is a string of letters, one ranking per letter, taken in turn by the proof's depth:
`s` (smart), `S` (smart, loop breakers not delayed), `o`/`O` (an oracle, after a goal-number or a
smart presort), `p`/`P` (SAPIC), `c`/`C` (goal number), `i`/`I` (injective), and `{name}`, the
model's `tactic: name`.  A `tactic:` block that no ranking names is not used.  The smart ranking
itself reads the model's fact annotations: a fact marked `[+]` is solved first and one marked
`[-]` last, as a fact named `F_…` or `L_…` (`isSolveFirstFact`, `isSolveLastFact`,
lib/theory/src/Theory/Model/Fact.hs).  The names `F_…` and `L_…` are part of the default, which
Tamalean's default ranking (`Heuristic.tamarinSmart`) follows; the marks are given by the model,
and Tamalean's reader skips them.

So a model gives guidance where some lemma is ranked by anything other than `s`, or where it has
`[+]`/`[-]` marks and some lemma is ranked by a smart ranking.  Its kinds:

* `oracle`: a ranking with `o` or `O` (in the file, or `--heuristic=o --oraclename=…`);
* `tactic`: a ranking `{name}`;
* `built-in ranking`: any other letters than `s` (`S`, `p`, `C`, `sC`, …);
* `[+]/[-] marks`.
"""

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I leaves the script's dir out
import benchlib  # noqa: E402

AUTO_SOURCES = "Tamarin's generated sources lemma (--auto-sources)"
KINDS = ["oracle", "tactic", "built-in ranking", "[+]/[-] marks", AUTO_SOURCES]
CONFIG_AUTO_RE = re.compile(r'(?m)^\s*configuration\s*:\s*"[^"]*--auto-sources')

DEFAULT = "s"


def strip_comments(text):
    """The text without `//` and (nested) `/* */` comments; strings are kept as they are."""
    out, i, n, depth, in_str = [], 0, len(text), 0, False
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth:
            if two == "/*":
                depth += 1
                i += 2
            elif two == "*/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append(c)
                i += 1
            continue
        if in_str:
            out.append(c)
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
            out.append(c)
            i += 1
        elif two == "/*":
            depth = 1
            i += 2
        elif two == "//":
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def split_top(s, sep=","):
    """`s` split at `sep` outside brackets, braces and strings."""
    out, depth, cur, in_str = [], 0, [], False
    for c in s:
        if in_str:
            cur.append(c)
            in_str = c != '"'
            continue
        if c == '"':
            in_str = True
        elif c in "[{(":
            depth += 1
        elif c in "]})":
            depth -= 1
        elif c == sep and depth == 0:
            out.append("".join(cur))
            cur = []
            continue
        cur.append(c)
    out.append("".join(cur))
    return [x.strip() for x in out if x.strip()]


LEMMA_RE = re.compile(
    r'(?m)^\s*lemma\s+([A-Za-z0-9_]+)\s*(?:\[((?:[^\[\]"]|"[^"]*"|\[[^\]]*\])*)\])?\s*:\s*'
    r'(all-traces|exists-trace)?\s*"([^"]*)"')
THEORY_HEURISTIC_RE = re.compile(r'(?m)^\s*heuristic\s*:\s*(.*?)\s*$')
TACTIC_RE = re.compile(r'(?m)^\s*tactic\s*:\s*([A-Za-z0-9_]+)')
MARK_RE = re.compile(r'\)\s*\[\s*([+-])\s*\]')


def lemmas(text):
    """Each lemma of the file: name, attributes, all-traces (the default), formula, in order."""
    t = strip_comments(text)
    return [(n, split_top(attrs or ""), q != "exists-trace", f)
            for n, attrs, q, f in LEMMA_RE.findall(t)]


def cli_heuristic(args):
    """The ranking the command line gives (`--heuristic=…`, with `--oraclename=…`), or None."""
    h = next((a.split("=", 1)[1] if "=" in a else DEFAULT
              for a in args if a.startswith("--heuristic")), None)
    if h is None:
        return None
    name = next((a.split("=", 1)[1] for a in args if a.startswith("--oraclename=")), None)
    return f'{h} "{name}"' if name and re.search(r"[oO]", h) else h


def letters(ranking):
    """The rankings of a ranking string, one per letter, `{name}` as one: `sC` -> ['s', 'C']."""
    r = re.sub(r'"[^"]*"', "", ranking)
    return re.findall(r"\{[^}]*\}|[A-Za-z]", r)


def read(text, args=()):
    """What the model gives Tamarin's search: the theory's ranking, the tactics, each lemma's
    ranking (by Tamarin's precedence), the marks, and the kinds of guidance."""
    t = strip_comments(text)
    m = THEORY_HEURISTIC_RE.search(t)
    theory = m.group(1) if m else None
    cli = cli_heuristic(list(args))
    per_lemma = {}
    for n, attrs, at, f in lemmas(text):
        lh = next((a.split("=", 1)[1].strip() for a in attrs
                   if re.match(r"heuristic\s*=", a)), None)
        per_lemma[n] = cli or lh or theory or DEFAULT
    # in rules, and on the action atoms of formulas, which are goals too
    marks = [(m.start(), m.group(1)) for m in MARK_RE.finditer(t)]
    # `--auto-sources` (on the command line, or in a `configuration:` block, which Tamarin honours
    # too): Tamarin generates a sources lemma, `AUTO_typing`, and refines the sources of every
    # lemma with it; Tamalean has no counterpart, so it is guidance without a port for every lemma
    auto = "--auto-sources" in args or bool(CONFIG_AUTO_RE.search(t))
    kinds = {AUTO_SOURCES} if auto else set()
    # where no lemma is read (accountability lemmas, processes), the theory's ranking still counts
    for r in list(per_lemma.values()) or [x for x in (cli or theory,) if x]:
        kinds.update(kinds_of(r, len(marks)))
    return {"theory": theory, "cli": cli, "lemmas": per_lemma,
            "auto_sources": auto,
            "tactics": TACTIC_RE.findall(t), "marks": len(marks),
            "kinds": [k for k in KINDS if k in kinds]}


def kinds_of(ranking, marks):
    """The kinds of guidance a lemma ranked by `ranking` gets, in a model with `marks` marks."""
    ls = letters(ranking)
    k = set()
    if any(x in ("o", "O") for x in ls):
        k.add("oracle")
    if any(x.startswith("{") for x in ls):
        k.add("tactic")
    if any(x not in ("s", "o", "O") and not x.startswith("{") for x in ls) or (
            len(set(ls)) > 1 and "s" in ls):
        k.add("built-in ranking")
    if marks and any(x not in ("o", "c", "C") for x in ls):
        k.add("[+]/[-] marks")
    return [x for x in KINDS if x in k]


def main():
    """Count the trace-mode models by guidance; with --list, list them.  Tamalean runs only
    trace-mode models, not the diff-equivalence ones."""
    import argparse
    import collections
    ap = argparse.ArgumentParser(description=main.__doc__)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--all", action="store_true",
                    help="also the diff-equivalence models, not only the trace-mode ones")
    a = ap.parse_args()
    m = benchlib.load_manifest()
    by = collections.defaultdict(list)
    for s, x in benchlib.iter_models(m):
        if not a.all and not benchlib.lean_in_scope(x):
            continue
        p = benchlib.model_path(s, x)
        if not p.exists():
            # not fetched (cache/): what the manifest records, without the marks
            ls = letters(cli_heuristic(x.get("tamarin_args", [])) or "".join(
                x.get("heuristic", []) + x.get("lemma_heuristics", [])))
            ks = ["oracle"] * any(c in ("o", "O") for c in ls) + \
                ["tactic"] * bool(x.get("tactics") and any(c.startswith("{") for c in ls)) + \
                ["built-in ranking"] * any(c not in ("s", "o", "O") and not c.startswith("{")
                                           for c in ls)
            by[("not fetched (from the manifest; marks unknown)",) + tuple(ks)].append(x["id"])
            continue
        info = read(p.read_text(encoding="utf-8", errors="replace"), x.get("tamarin_args", []))
        by[("guidance" if info["kinds"] else "none",) + tuple(info["kinds"])].append(x["id"])
    for k, ids in sorted(by.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        print(f"{len(ids):4}  {k[0]}: {', '.join(k[1:]) or '-'}")
        if a.list:
            for i in ids:
                print(f"        {i}")


if __name__ == "__main__":
    main()
