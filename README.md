# tamalean-bench

[![CI Status](https://github.com/verse-lab/tamalean-bench/actions/workflows/bench.yml/badge.svg?branch=main)](https://github.com/verse-lab/tamalean-bench/actions/workflows/bench.yml?query=branch%3Amain)
[![Nightly Status](https://github.com/verse-lab/tamalean-bench/actions/workflows/nightly.yml/badge.svg?branch=main)](https://github.com/verse-lab/tamalean-bench/actions/workflows/nightly.yml?query=branch%3Amain)

A benchmark of Tamarin models for [Tamalean](https://github.com/verse-lab/tamalean), the
kernel-checked reimplementation of Tamarin's constraint solving in Lean. It lives in its own
repository so that Tamalean's CI does not run it on every push: a run here tests the Tamalean
commit that the `tamalean` submodule pins, and bumping the submodule is how a new version enters
the benchmark.

## What is in it

- `models/manifest.toml` lists the sources (repositories at pinned commits, archives pinned by
  their sha256), every `.spthy` file in them, and the papers they belong to, with the fields of
  each paper's DBLP record. Each model of the benchmark has an `id`, its files (the model, the
  files it includes, its oracle) with their sha256, the flags Tamarin runs it with
  (`tamarin_args`, and `tamarin_args_basis` for where they come from), and its scope on the Lean
  side (`lean_scope`). Stored proofs, generated targets and variants that do not terminate are
  listed without an id.
- `models/<id>/` holds each model: its files, copied unchanged when their license allows it, and
  a `SOURCE.txt` that documents it: the paper(s) it belongs to (authors, title, venue, year and
  DOI as the DBLP record gives them, and the link to the record), the link to the online source,
  the commit or archive hash, the license and why the files may or may not be copied, the flags
  Tamarin runs it with, and how long Tamarin takes on it, as measured here and as its authors or
  Tamarin's own CI report it. `models/<source>/` holds the license text of each source whose
  files are copied. A model that may not be redistributed has only its `SOURCE.txt` here;
  `scripts/fetch_models.py` fetches its files into `cache/<id>/`.
- `Bench/<id>.lean` is the Lean side of one model: the model read by Tamalean's `.spthy` reader
  and one `certify` per lemma, generated from the manifest. `Bench/Harness.lean` has the commands
  these modules use; `Bench.lean` imports only the harness. A lemma reuses the `[reuse]` lemmas
  that Tamarin reuses in its proof, through `certify with Theory.Lemmas.l.reused`; a reused lemma
  that has no proof in the run (its proof failed, it was stopped at the time limit, or it was not
  run in the lemma's process) is assumed with `sorry`, with a warning, and listed under
  `assumes`.
- `results/tamarin/<id>.json` and `results/tamalean/<id>.json` are each tool's committed results
  per model; `results/summary.md` sums them up; `results/tamarin/long-runs.txt` lists the lemmas
  and models that reached a limit here, for a run with more time or memory;
  `results/tamarin/progress.txt` logs the Tamarin runs in the order they finished.
- `heuristics/` is for model-specific search heuristics, the counterpart of Tamarin's oracles and
  tactics for Tamalean's search (none yet).

Not committed: `cache/` (the models that may not be redistributed, and downloaded archives),
`proofs/` (the proofs Tamarin finds: its `--output` file per lemma, and its tree as JSON),
`runs/` (the raw output of every run) and `bench.local.toml` (the settings of one machine).

## How results are compared

A comparison is only meaningful at equal guidance. Every result says which of three settings it
belongs to (its `setting` field), and results are compared only within one setting:

1. **No guidance.** Tamarin's built-in heuristic against `certify` with the model's default
   sources.
2. **A ranking.** Tamarin with the model's oracle, heuristic or tactic against Tamalean's search
   with a model-specific heuristic from `heuristics/`.
3. **A finished proof.** Tamarin's saved proof replayed by Tamalean and checked by Lean's kernel.
   This measures checking, not search.

Tamarin runs each model with the flags and the oracle its authors give, so a model with an oracle
belongs to the second setting. The Lean side runs `certify` with the lemmas Tamarin reuses, the
first setting.

## The scripts

The scripts need Python 3.11 or later and nothing else, and run with `python3 -I` from any
directory. Each prints its options with `--help`.

| script | what it does |
|---|---|
| `scripts/fetch_models.py` | Copies or fetches every model's files from its pinned source into `models/<id>/` (redistributable) or `cache/<id>/` (not), checks each file's sha256 against the manifest, and writes every `SOURCE.txt`. `--cache-only` fetches only what may not be redistributed; `--check` verifies the files in place; `--refetch --no-mirrors` downloads everything again and compares it with the copies. |
| `scripts/gen_sources.py` | Writes every `models/<id>/SOURCE.txt` from the manifest and `results/tamarin/`; `--check` reports the ones that differ. |
| `scripts/run_tamarin.py` | Runs Tamarin on each model, one lemma at a time (`--prove=<lemma>`), in the model's directory, with the model's flags and oracle, `+RTS -N4 -M8G -RTS`, a limit per lemma (600 s) and per model (1800 s); writes `results/tamarin/<id>.json`, the proofs under `proofs/<id>/` and their backup, `long-runs.txt` and `progress.txt`. `--plan` prints the order: the papers run first, one model from every directory of Tamarin's examples, then the rest. |
| `scripts/extract_proofs.py` | Reads Tamarin's proof scripts into a JSON tree per lemma (`proofs/<id>/<lemma>.json`) and adds each proof's size, depth, leaves and `solve` steps by goal kind to `results/tamarin/<id>.json`. With a file argument it prints the trees of that file. |
| `scripts/gen_lean.py` | Writes `Bench/<id>.lean` for every model of trace properties; `--check` reports stale modules. |
| `scripts/run_lean.py` | Runs each `Bench/<id>.lean` with `lake lean`, which loads Tamalean's precompiled engine, and writes `results/tamalean/<id>.json`: whether the reader accepted the model (or why not), and per lemma `proved`, `attack found`, `no trace`, `no verdict` (with the first line of `certify`'s report) or `timeout`, with its time and the reused lemmas it assumed (`assumes`), within a limit per lemma (600 s) and per model (1800 s). `--warnings-as-errors` runs Lean with `-DwarningAsError=true`, under which a lemma that assumes one ends as `error`. `--reader-only` only reads the models; `--accepted` runs the models the reader accepted; `--retime --measured-alone`, started with the machine to itself, times again the lemmas that ended with a verdict; `--quick` runs only the quick set, and `--out DIR` writes the results to `DIR/<id>.json` instead of `results/tamalean/`. |
| `scripts/quick_set.py` | The quick set CI runs on every push (`models/quick-set.txt`): `--check DIR` compares a quick run's results with the committed ones and fails on a lost verdict, `--ids` prints it. |
| `scripts/summarize.py` | Writes `results/summary.md`: both tools' outcomes per source and overall, the reasons for the reader's rejections, and a table per lemma for the papers run first. |
| `scripts/validate.py` | Checks the manifest, the copies under `models/` and every `SOURCE.txt` against each other. |
| `scripts/refresh.py` | Brings the derived files up to date with the results (the proofs' counts, Tamarin's warnings, the Lean outcomes, every `SOURCE.txt`, `results/summary.md`) and validates them; run it before committing results. |
| `scripts/curate_manifest.py` | Adds the id, the files with their sha256 and the Tamarin flags to new models of the manifest. |

### Running it

```sh
git submodule update --init tamalean   # Tamalean, public: verse-lab/tamalean
python3 -I scripts/fetch_models.py     # the models that may not be redistributed go to cache/

# Tamarin (the committed results are Tamarin 1.12.0 with Maude 3.5.1)
python3 -I scripts/run_tamarin.py --jobs 2
python3 -I scripts/extract_proofs.py

# Lean
lake exe cache get && lake build
python3 -I scripts/run_lean.py                              # every model
# or, on a shared machine: read every model, run the accepted ones, then time them alone
python3 -I scripts/run_lean.py --reader-only
python3 -I scripts/run_lean.py --accepted
python3 -I scripts/run_lean.py --retime --measured-alone    # with the machine to itself

python3 -I scripts/refresh.py          # SOURCE.txt files, summary.md and the checks
```

The settings of one machine go in `bench.local.toml` (not committed) or the environment:
`proof_backup` or `BENCH_PROOF_BACKUP` (a directory the proofs are copied to), `python2` or
`BENCH_PYTHON2` (a Python 2 interpreter for the oracles written for Python 2), and `[mirrors]`
(a local clone or archive per source id, read instead of downloading). `BENCH_LOCK` names a
command that every Tamarin process, and every `lake` call of `run_lean.py`, is started through,
such as a lock that shares a machine's build slots; the time spent waiting for it is not counted.

### Oracles

Tamarin runs an oracle directly, by its interpreter line, and many oracles of these models are
written for Python 2 and name `/usr/bin/python`. Where the interpreter an oracle names does not
exist, the runner leaves the oracle file unchanged and runs it with an interpreter of its
language (Python 2 for an oracle that is not Python 3 syntax). Each result lists under
`oracle_notes` how its oracles ran.

## CI

**What runs when.**

- **Every push, pull request and merge-queue entry** runs the quick checks
  (`.github/workflows/bench.yml`): the manifest, the generated modules, the build, and a quick
  set of models whose verdicts must not regress.
- **At 04:00 Singapore** (20:00 UTC), "Nightly" (`.github/workflows/nightly.yml`) runs every
  model on `main`. Its results are artifacts named with the Tamalean commit.

The nightly workflow can also be started by hand, and runs only in `verse-lab/tamalean-bench`.

`bench.yml`, on every push, pull request and merge-queue entry:

1. **Manifest and SOURCE.txt files** (`validate`): `scripts/validate.py`, which needs neither
   Lean nor Tamalean.
2. **Generated modules** (`modules`): fetches the models that may not be redistributed, runs
   `scripts/gen_lean.py`, and uploads `Bench/` (every model's generated module, with the harness
   they import) as the artifact `bench-modules`. It needs neither Lean nor Tamalean.
3. **Build Tamalean and the harness** (`build`): checks out the `tamalean` submodule (public),
   installs elan, restores the build cache (keyed by the toolchain, the packages, the submodule's
   commit and the hand-written Lean files the build compiles), fetches Mathlib's build of the
   modules Tamalean imports with `lake exe cache get`, runs `lake build`, and saves the cache.
4. **Quick models** (`quick`): runs the models listed in `models/quick-set.txt` with
   `scripts/run_lean.py --quick --out quick-results` (600 s per lemma, 1200 s per model), then
   `scripts/quick_set.py --check quick-results`, which fails, naming the model and the lemma,
   where a verdict of the committed results is lost: a lemma proved, an attack found, a model
   the reader accepted. Times are not compared. The results are the artifact `quick-results`.
   The quick set covers proved lemmas, attacks, induction, a `[sources]` refinement, reuse and a
   model the reader rejects, in about 15 minutes on a runner.

`nightly.yml`, at 04:00 Singapore and by hand, on `main`, in `verse-lab/tamalean-bench` only:

1. **Build Tamalean and the harness** (`build`), as above.
2. **Lean side** (`lean`), in four shards: fetches the models that may not be redistributed and
   runs `scripts/run_lean.py` on its share, which generates the modules first and records in each
   result the commit it was measured with, with 300 s per lemma and 900 s per model, and uploads
   its results.
3. **Summary** (`summary`): fetches the models that may not be redistributed, merges the shards,
   runs `scripts/summarize.py`, and uploads `results/` as the artifact
   `results-<Tamalean commit>` (the shards' are `tamalean-shard-<n>-<Tamalean commit>`). CI
   commits nothing.

Tamarin does not run in CI: its runs take hours to days, so the committed results under
`results/tamarin/` stand for it. Tamalean's own CI never runs this benchmark.

## License

The repository's own files (the scripts, the harness and the ports, the manifest, the
`SOURCE.txt` files, the results, this README and the workflows) are under the Apache License 2.0,
as Tamalean is: see `LICENSE`, a copy of Tamalean's.

The files in `models/<id>/` keep the license of the source they come from. Each `SOURCE.txt` says
which, and why the files may be copied, and `models/<source>/` holds the license texts. The
sources whose files are copied:

| source | license | license text | models |
|---|---|---|---|
| [tamarin-prover@1.10.0](https://github.com/tamarin-prover/tamarin-prover) | GPL-3.0 | `models/tamarin/` | 662 |
| [tamarin-prover@develop](https://github.com/tamarin-prover/tamarin-prover) | GPL-3.0 | `models/tamarin-dev/` | 176 |
| [viperproject/protocol-verification-refinement](https://github.com/viperproject/protocol-verification-refinement) | MPL-2.0 | `models/tamigloo/` | 2 |
| [viperproject/diodon-artifact](https://github.com/viperproject/diodon-artifact) | Apache-2.0 | `models/diodon/` | 2 |
| [freedomofpress/securedrop-protocol-models](https://github.com/freedomofpress/securedrop-protocol-models) | MIT | `models/securedrop/` | 1 |
| [tamarin-pq3/tamarin-pq3](https://github.com/tamarin-pq3/tamarin-pq3) | MIT | `models/pq3/` | 4 |
| [AKMA-Plus/AKMA-Plus-Tamarin](https://github.com/AKMA-Plus/AKMA-Plus-Tamarin) | CC-BY-4.0 (via Zenodo record; none on GitHub) | `models/akma-plus/` | 1 |
| [zenodo:16736982 (WireGuard hybridization)](https://doi.org/10.5281/zenodo.15551056) | GPL-3.0 (README); Zenodo metadata says CC-BY-4.0 | `models/wg-hybrid/` | 12 |
| [zenodo:15357178 (One For All, aggregate signatures)](https://doi.org/10.5281/zenodo.15357178) | MIT | `models/one-for-all/` | 33 |

Models whose source states no license (133 models of 7 sources) are not in the repository:
`scripts/fetch_models.py` fetches them into `cache/`, which is not committed. The citations in
`models/manifest.toml` are read from DBLP, whose data is released under CC0 1.0.
