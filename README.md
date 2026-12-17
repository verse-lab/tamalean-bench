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
- `Bench/<id>.lean` is the Lean side of one model, in plain Tamalean: the model read by
  `tamarin_theory_file`, and its lemmas proved by `certify_theory`, as `tamarin-prover --prove`
  proves the file (see "How results are compared" and "A generated module"). These modules are
  **generated, not committed**: `scripts/gen_lean.py` writes them from the manifest and the model
  files, and `scripts/run_lean.py` runs it first. `Bench/Harness.lean` has the one command
  Tamalean lacks, `bench_certify_theory … except [l, …]`, with which `scripts/run_lean.py`
  resumes a model after a lemma stopped at its time limit; `Bench.lean` imports only the
  harness.
- `results/tamarin/<id>.json` and `results/tamalean/<id>.json` are each tool's committed results
  per model; `results/summary.md` sums them up; `results/tamarin/long-runs.txt` lists the lemmas
  and models that reached a limit here, for a run with more time or memory;
  `results/tamarin/progress.txt` logs the Tamarin runs in the order they finished.
- The ports of the models' guidance sit next to the model: `models/<id>/oracle.lean` for
  `oracle.py`, `marks.lean` for its `[+]` premises (library `Guidance`; the shared part in
  `Bench/Guidance.lean`).

Not committed: the generated modules `Bench/<id>.lean` (and `Bench/<id>.spthy`, the theories
Tamarin writes with `--auto-sources`), `cache/` (the models that may not be redistributed, and
downloaded archives),
`proofs/` (the proofs Tamarin finds: its `--output` file per lemma, and its tree as JSON),
`runs/` (the raw output of every run) and `bench.local.toml` (the settings of one machine).

## How results are compared

Each model runs once, as Tamarin runs it, with the guidance the model gives (`setting`: "the
model's guidance"): a comparison is only meaningful at equal guidance.

**What guidance is.** Tamarin ranks a lemma's goals by the first of: the command line's
`--heuristic=…`, the lemma's `heuristic=…`, the theory's `heuristic:` line, and its default
smart ranking `s`, which reads the model's `[+]`/`[-]` marks. A model gives guidance where some
lemma is ranked by anything other than `s` (an oracle, a tactic, another built-in ranking), where
a smart ranking reads marks, or where it uses `--auto-sources`. `scripts/guidance.py` reads it
and counts the models by its kinds.

**How each tool runs.**

- **Tamarin** runs with the model's flags, oracle, heuristic and tactics. Its result records
  whether the model gives guidance (`guidance`: `followed` or `none`) and its kinds.
- **Tamalean** proves the lemmas with `certify_theory`, which follows their attributes as Tamarin
  does (induction for `[sources]` and `[use_induction]`, the table refined by the `[sources]`
  lemmas, the `[reuse]` lemmas; a lemma it does not prove is declared with `sorry` and still
  reused). Fuel 1000 makes the time limit the bound. Lemmas on `KU` or `KD` are stated over the
  non-redundant traces. The reader skips the guidance written in the file; each lemma's
  `guidance` is one of:
  - `none`: Tamarin's default `s`, in a model without marks; Tamalean's default, `tamarinSmart`;
  - `ported`: a port next to the model ranks it, through the module's `DefaultHeuristic`:
    `marks.lean` for `s` with marks, `oracle.lean` for `oracle.py` (its lines as a `GoalOracle`,
    ranked by Tamalean's `O`);
  - `not ported`: any other guidance.

  Tamalean has no `--auto-sources`, so for the models Tamarin runs with it, Tamalean reads the
  theory Tamarin writes (`tamarin-prover --auto-sources --output=…`, without `--prove`), taken as
  Tamarin's own reading of the model: where Tamarin generates the sources lemma `AUTO_typing`,
  the lemmas are `ported`; where it generates nothing, Tamalean reads the model; where Tamarin
  fails, the model's lemmas are `not ported`.

  **A model with a `not ported` lemma is skipped**: no module, no Lean run; its result says
  `skipped`, with those lemmas (`unported`). The summary leaves skipped models out of every count
  and table, Tamarin's too, and lists them apart.

**What a result records.** The code it was measured with: the benchmark's commit (`bench_commit`,
which fixes the generator, the harness and the manifest) and whether its worktree had changes
outside `results/` (`bench_dirty`); for Tamalean also the submodule's commit and changes
(`tamalean_commit`, `tamalean_dirty`) and the Lean toolchain; for Tamarin, its version and
Maude's. A new result replaces the model's file.

Results of the old settings (`no guidance`, `a ranking`) stay in `results/` until a new run
replaces them; the summary marks them as old.

## A generated module

The module of `diodon/ssm-agent/model/protocol-model`, as `python3 -I scripts/gen_lean.py` writes
it to `Bench/diodon/ssm-agent/model/protocol-model.lean` (the example to replace when the
generator changes):

```lean
import Tamalean.Core
import Tamalean.Theories
import diodon.«ssm-agent».model.«protocol-model».marks
import diodon.«ssm-agent».model.«protocol-model».oracle

/-!
# `diodon/ssm-agent/model/protocol-model`

The model `models/diodon/ssm-agent/model/protocol-model/protocol-model.spthy`, read by Tamalean's
`.spthy` reader, and its lemmas proved by `certify_theory` as `tamarin-prover --prove` proves them.
Each lemma is ranked as Tamarin ranks it, by the instance below.  Generated by `scripts/gen_lean.py`
from `models/manifest.toml`; do not edit.
-/

set_option maxHeartbeats 0
set_option tamalean.timing "json"

tamarin_theory_file "../../../../models/diodon/ssm-agent/model/protocol-model/protocol-model.spthy" restating_non_redundant [«agent_recv_transport_valid»]

open Tamalean.Core.Refutation in
/-- Each lemma ranked by the port of Tamarin's ranking for it, any other by Tamalean's default. -/
instance : DefaultHeuristic «SSM».registry :=
  -- s with the model's [+] premises
  let s := Bench.Guidance.«diodon/ssm-agent/model/protocol-model».smart «SSM».registry
  -- O with the port of oracle.py
  let o := Bench.Guidance.«diodon/ssm-agent/model/protocol-model».oracle «SSM».registry
  ⟨Bench.Guidance.byLemma [
    ("agent_recv_sign_response_valid", s),            -- Tamarin: s
    ("client_recv_sign_response_valid", s),           -- Tamarin: s
    ("agent_recv_transport_valid", s),                -- Tamarin: s
    ("kms_sign_response_unique", o),                  -- Tamarin: o "./oracle.py"
    ("loop_induction_client", o),                     -- Tamarin: o "./oracle.py"
    ("loop_induction_agent", o),                      -- Tamarin: o "./oracle.py"
    ("Agent_can_finish_wo_reveal", s),                -- Tamarin: s
    ("Client_can_finish_wo_reveal", s),               -- Tamarin: s
    ("x_is_secret", o),                               -- Tamarin: o "./oracle.py"
    ("y_is_secret", o),                               -- Tamarin: o "./oracle.py"
    ("AgentSendEncryptedSessionKey_is_unique", o),    -- Tamarin: o "./oracle.py"
    ("SharedSecret_is_secret", o),                    -- Tamarin: o "./oracle.py"
    ("injectiveagreement_agent", o),                  -- Tamarin: o "./oracle.py"
    ("injectiveagreement_client", o)]                 -- Tamarin: o "./oracle.py"
    (Heuristic.tamarinSmart «SSM».registry)⟩

certify_theory «SSM» 1000
```

- The imports are Tamalean and the ports of the model's guidance (its `[+]` premises and its
  oracle, next to the model). `tamalean.timing "json"` makes every command of the module report
  its outcome and time in one line, which `scripts/run_lean.py` reads (it passes
  `-Dtamalean.timingFile=…`, so the lines go to a file).
- `tamarin_theory_file` reads the model with Tamalean's reader and states its lemma on `KU` over
  the non-redundant traces.
- The `DefaultHeuristic` instance ranks each lemma by the port of Tamarin's ranking for it
  (`Bench.Guidance.byLemma`), any other lemma by Tamalean's default. A model without guidance
  has no instance.
- `certify_theory «SSM» 1000` proves the lemmas as `tamarin-prover --prove` does: the three
  `[sources]` lemmas by induction, the model's table refined by them, then every other lemma in
  the file's order, by induction where Tamarin's attributes ask for it, each reusing the lemmas
  Tamarin reuses. Its "Try this" lists the commands it runs.
- Where a lemma reaches its time limit, `scripts/run_lean.py` stops the process and runs the
  lemmas after it in a copy of the module whose last line is `bench_certify_theory «SSM» 1000
  except [l, …]`, with the lemmas already run: the same commands without proving those lemmas,
  each declared with `sorry` where a later command needs it, as Tamarin's `--prove` takes the
  lemmas it does not prove (`Bench/Harness.lean`).

**The modules of all models.** Run `python3 -I scripts/gen_lean.py --auto-sources`, with
`tamarin-prover` and Maude on `PATH` (with `cache/` fetched by `scripts/fetch_models.py`, for the
models that may not be redistributed; without it, those are skipped with a note).
`scripts/run_lean.py` runs it first, but without `--auto-sources`, which a fresh clone needs once.
Every CI run also has them: the job "Generated modules" (`modules`, in both workflows) keeps
`Bench/`, with Tamarin's theories, as its artifact `bench-modules`.

## The scripts

The scripts need Python 3.11 or later and nothing else, and run with `python3 -I` from any
directory. Each prints its options with `--help`.

| script | what it does |
|---|---|
| `scripts/fetch_models.py` | Copies or fetches every model's files from its pinned source into `models/<id>/` (redistributable) or `cache/<id>/` (not), checks each file's sha256 against the manifest, and writes every `SOURCE.txt`. `--cache-only` fetches only what may not be redistributed; `--check` verifies the files in place; `--refetch --no-mirrors` downloads everything again and compares it with the copies. |
| `scripts/gen_sources.py` | Writes every `models/<id>/SOURCE.txt` from the manifest and `results/tamarin/`; `--check` reports the ones that differ. |
| `scripts/run_tamarin.py` | Runs Tamarin on each model, one lemma at a time (`--prove=<lemma>`), in the model's directory, with the model's flags and oracle, `+RTS -N4 -M8G -RTS`, a limit per lemma (600 s) and per model (1800 s); writes `results/tamarin/<id>.json`, the proofs under `proofs/<id>/` and their backup, `long-runs.txt` and `progress.txt`. `--plan` prints the order: the papers run first, one model from every directory of Tamarin's examples, then the rest. |
| `scripts/extract_proofs.py` | Reads Tamarin's proof scripts into a JSON tree per lemma (`proofs/<id>/<lemma>.json`) and adds each proof's size, depth, leaves and `solve` steps by goal kind to `results/tamarin/<id>.json`. With a file argument it prints the trees of that file. |
| `scripts/guidance.py` | Reads the guidance each model gives Tamarin's search, lemma by lemma, and whether Tamalean has a port of it; by default, counts the trace-mode models by guidance (`none`, `ported`, or `not ported`: skipped) and kind (`--list` lists them). |
| `scripts/gen_lean.py` | Writes `Bench/<id>.lean` (not committed) for every model of trace properties whose file is there: the model read by `tamarin_theory_file`, the port of each lemma's ranking where there is one (a `DefaultHeuristic` instance), and `certify_theory` with fuel 1000; a model where some lemma's guidance has no port is skipped and gets no module. `--auto-sources` first has Tamarin (with Maude) write `Bench/<id>.spthy` for each model it runs with `--auto-sources`, which `guidance.py` and `summarize.py` read too. `--check` reports stale modules. |
| `scripts/run_lean.py` | Generates the modules (`gen_lean.py`), then runs each `Bench/<id>.lean` with `lake lean`, which loads Tamalean's precompiled engine, and writes `results/tamalean/<id>.json` from the lines `tamalean.timing` writes to `runs/lean/<id>.timing.jsonl`: whether the reader accepted the model (or why not), the commits it was measured with, the table the `[sources]` lemmas refine (`sources`), and per lemma its guidance (`none` or `ported`) and `proved`, `attack found`, `no trace`, `no verdict` (with the first line of `certify`'s report) or `timeout`, with its time, within a limit per lemma (600 s) and per model (1800 s). A lemma stopped at its limit is followed by a new process for the lemmas after it (`bench_certify_theory … except` the lemmas already run). A model where some lemma's guidance has no port is not run; its result says `skipped`. `--reader-only` only reads the models; `--accepted` runs the models the reader accepted; `--retime --measured-alone`, started with the machine to itself, times again the lemmas that ended with a verdict; `--quick` runs only the quick set, and `--out DIR` writes the results to `DIR/<id>.json` instead of `results/tamalean/`. |
| `scripts/quick_set.py` | The quick set CI runs on every push (`models/quick-set.txt`): `--select` chooses it from a run's results (`results/tamalean/`, or `--results DIR`, e.g. a nightly's artifact), `--check DIR` compares a quick run's results with the committed ones and fails on a lost verdict, `--ids` prints it. |
| `scripts/summarize.py` | Writes `results/summary.md`: the Tamalean commits of the results, both tools' outcomes per source and overall, the reasons for the reader's rejections, and a table per lemma for the papers run first, all without the skipped models; and the list of the skipped models, with the guidance that has no port. |
| `scripts/validate.py` | Checks the manifest, the copies under `models/` and every `SOURCE.txt` against each other. |
| `scripts/refresh.py` | Brings the derived files up to date with the results (the proofs' counts, Tamarin's warnings, the Lean outcomes, every `SOURCE.txt`, `results/summary.md`) and validates them; run it before committing results. |
| `scripts/curate_manifest.py` | Adds the id, the files with their sha256 and the Tamarin flags to new models of the manifest. |
| `scripts/sync_pins.py` | Sets `lean-toolchain` and the packages' revisions in `lake-manifest.json` to those the `tamalean` submodule pins; `--check` only compares. |

### Running it

```sh
git submodule update --init tamalean   # Tamalean, public: verse-lab/tamalean
python3 -I scripts/fetch_models.py     # the models that may not be redistributed go to cache/

# Tamarin (the committed results are Tamarin 1.12.0 with Maude 3.5.1)
python3 -I scripts/run_tamarin.py --jobs 2
python3 -I scripts/extract_proofs.py

# Lean
lake exe cache get && lake build
python3 -I scripts/gen_lean.py --auto-sources               # Tamarin's theories, then the modules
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
- **Every day at 02:00 Singapore** (18:00 UTC), "Update submodules"
  (`.github/workflows/update-submodules.yml`) moves the `tamalean` submodule to `main` of
  `verse-lab/tamalean`, with its toolchain and package pins (`scripts/sync_pins.py`). Where the
  commit changed, it opens or updates the pull request
  `auto-update-submodules` (with a link to Tamalean's changes), approves it, and turns on
  auto-merge, so that it is merged once the quick checks pass.
- **At 04:00 Singapore** (20:00 UTC), "Nightly" (`.github/workflows/nightly.yml`) runs every
  model on `main`, so it measures what the update merged. Its results are artifacts named with
  the Tamalean commit.

Both scheduled workflows can also be started by hand, and run only in
`verse-lab/tamalean-bench`.

`bench.yml`, on every push, pull request and merge-queue entry:

1. **Manifest and SOURCE.txt files** (`validate`): `scripts/validate.py`, which needs neither
   Lean nor Tamalean.
2. **Generated modules** (`modules`): fetches the models that may not be redistributed,
   installs Tamarin 1.12.0 and Maude 3.5.1 from their releases (`.github/actions/install-tamarin`),
   runs `scripts/gen_lean.py --auto-sources`, and uploads `Bench/` (every model's generated module
   and Tamarin's theories, with the harness and the shared part of the ports they import) as the
   artifact `bench-modules`. It needs neither Lean nor Tamalean. Tamarin runs only here; the
   later jobs download this artifact.
3. **Build Tamalean and the harness** (`build`): checks out the `tamalean` submodule (public),
   installs elan, restores the build cache (keyed by the toolchain, the packages, the submodule's
   commit and the hand-written Lean files the build compiles), fetches Mathlib's build of the
   modules Tamalean imports with `lake exe cache get`, runs `lake build`, and saves the cache.
4. **Quick models** (`quick`): downloads `bench-modules`, runs the models listed in
   `models/quick-set.txt` with `scripts/run_lean.py --quick --out quick-results` (600 s per
   lemma, 1200 s per model), then
   `scripts/quick_set.py --check quick-results`, which fails, naming the model and the lemma,
   where a verdict of the committed results is lost: a lemma proved, an attack found, a model
   the reader accepted. Times are not compared. The results are the artifact `quick-results`.
   The quick set covers proved lemmas, attacks, induction, a `[sources]` refinement, reuse and a
   model the reader rejects, in about 15 minutes on a runner (chosen by `scripts/quick_set.py
   --select`).

`nightly.yml`, at 04:00 Singapore and by hand, on `main`, in `verse-lab/tamalean-bench` only:

1. **Build Tamalean and the harness** (`build`), and **Generated modules** (`modules`), as
   above.
2. **Lean side** (`lean`), in four shards: fetches the models that may not be redistributed,
   downloads `bench-modules`, and runs `scripts/run_lean.py` on its share, which generates the
   modules first and records in each result the commits it was measured with, with 300 s per
   lemma and 900 s per model, and uploads its results.
3. **Summary** (`summary`): fetches the models that may not be redistributed, downloads
   `bench-modules`, merges the shards, runs `scripts/summarize.py`, and uploads `results/` as the
   artifact `results-<Tamalean commit>` (the shards' are `tamalean-shard-<n>-<Tamalean commit>`).
   CI commits nothing.

Tamarin's proofs do not run in CI: they take hours to days, so the committed results under
`results/tamarin/` stand for them. Tamalean's own CI never runs this benchmark.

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
