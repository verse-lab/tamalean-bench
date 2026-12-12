import Tamalean.Core
import Tamalean.Theories
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The benchmark's harness

Two commands for the modules `scripts/gen_lean.py` generates, one per model.  The harness
imports Tamalean's core, its equational theories (Diffie–Hellman, xor, multiset, …), which the
reader's models of those builtins refer to, and its tactics.

* `bench_model "path.spthy"` reads the model with Tamalean's reader (`tamarin_theory_file`);
* `bench_certify "lemma" Theory.Lemmas.lemma` states the lemma and proves it with `certify`,
  reusing the lemmas Tamarin reuses in its proof: it declares the theorem
  `Bench.Proofs.lemma : Theory.Lemmas.lemma := by certify with Theory.Lemmas.lemma.reused`, where
  the reader's list `Theory.Lemmas.lemma.reused` has the all-traces `[reuse]` lemmas before it
  that Tamarin reuses (`[]` where there are none), each taken with the theorem that proves it; a
  lemma the reader restates has no list, and is proved by plain `certify`.  The theorem is
  elaborated on the command's thread (`Elab.async false`), so its time includes the kernel's
  check of the proof.

**Reused lemmas without a proof.**  As in Tamarin, a lemma reuses its helpers whatever became of
their own proofs.  A helper with no proof in this run (its proof failed; it was stopped at the
time limit; it was not run in this process, as when the runner resumes a model after a lemma it
stopped) is assumed: where no theorem proves it, the harness declares `Bench.Assumed.helper`
with `sorry`, and for each lemma that reuses it, it logs a warning of its own that names the
lemma, the helper and why it has no proof here, so that a run with `-DwarningAsError=true` fails
on it.  A helper whose theorem depends on `sorry` gets the same warning: a failed proof, which
Lean declares with `sorry` after its error, or a proof that reuses such a helper.  Lean may warn
that the declaration uses `sorry` as well.  The runner says what became of the lemmas of the
model's earlier processes (`bench.proved`, `bench.stopped`, `bench.failed`), so that the warning
can say why.

Each command writes one line `BENCH <kind> <json>` as soon as it is done (and one line `BENCH
start <json>` before it starts), with the outcome, the first error and the time in milliseconds,
to the file `BENCH_EVENTS` names; a lemma's line lists the helpers it assumed under `assumes`
(`[{"name": …, "why": …}]`, empty when none).  `scripts/run_lean.py` reads them as they come, and
stops a lemma that runs past its time limit.  The errors themselves are reported as usual.

The reader and `certify` run with `warningAsError` off, so that their outcomes, errors and
messages are the same with the option and without it; where the option is on, the warnings they
logged are made errors afterwards, as Lean would have made them, and a lemma's line lists those
of its run (the warnings about its assumed helpers among them) under `warning_errors`.

The option `bench.only` (`lake lean Bench/….lean -- -Dbench.only=a,b`) restricts
`bench_certify` to the lemmas it lists, so that the runner can resume a model after a lemma it
stopped.
-/

namespace Bench

open Lean Elab Command

register_option bench.only : String := {
  defValue := ""
  descr := "a comma-separated list of the lemmas `bench_certify` runs (every lemma when empty)"
}

register_option bench.proved : String := {
  defValue := ""
  descr := "the lemmas an earlier process of the same model proved (comma-separated), for the \
    warning about a reused lemma that this process did not run"
}

register_option bench.stopped : String := {
  defValue := ""
  descr := "the lemmas an earlier process of the same model was stopped in at the time limit \
    (comma-separated), for the warning about a reused lemma that this process did not run"
}

register_option bench.failed : String := {
  defValue := ""
  descr := "the lemmas an earlier process of the same model ran without proving them \
    (comma-separated), for the warning about a reused lemma that this process did not run"
}

/-- One machine-readable line, appended at once to the file the environment variable
`BENCH_EVENTS` names (Lake passes a module's output on only when the module is done, so the
runner reads this file instead), and printed on standard output. -/
def emit (kind : String) (j : Json) : IO Unit := do
  let line := s!"BENCH {kind} {j.compress}"
  if let some path ← IO.getEnv "BENCH_EVENTS" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn line
    h.flush
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-- Run `k` with the Boolean options `names` set to `false`, and set them back afterwards. -/
def withOptionsOff (names : List Name) (k : CommandElabM α) : CommandElabM α := do
  let before := (← getScope).opts
  let restore (o : Options) (n : Name) : Options :=
    match before.find? n with
    | some v => o.insert n v
    | none => o.erase n
  modifyScope fun sc => { sc with opts := names.foldl (fun o n => o.setBool n false) sc.opts }
  try k
  finally modifyScope fun sc => { sc with opts := names.foldl restore sc.opts }

/-- Run `k` with `warningAsError` off (and the options `off` too), and return its result and the
texts of the errors and of the other messages it logged.  Where `warningAsError` is on, the
warnings `k` logged are made errors afterwards, as Lean would have made them, and their texts are
returned as well. -/
def logging (k : CommandElabM α) (off : List Name := []) :
    CommandElabM (α × List String × List String × List String) := do
  let strict := warningAsError.get (← getOptions)
  let n0 := (← get).messages.unreported.size
  let a ← withOptionsOff (warningAsError.name :: off) k
  let log := (← get).messages
  let msgs := log.unreported.toList.drop n0
  let errs ← (msgs.filter (·.severity == .error)).mapM (·.toString)
  let others ← (msgs.filter (·.severity != .error)).mapM (·.toString)
  let mut made : Array String := #[]
  if strict then
    let mut u := log.unreported
    for i in [n0:u.size] do
      let m := u[i]!
      if m.severity == .warning then
        let m := { m with severity := .error }
        u := u.set i m
        made := made.push (← m.toString)
    modify fun s => { s with messages := { log with unreported := u } }
  return (a, errs, others, made.toList)

/-- Elaborate `cmd` (with the options `off` set to `false`, see `logging`), and return the time
it took, and the texts of the errors, of the other messages it logged and of the warnings
`warningAsError` made errors. -/
def timedElab (cmd : Syntax) (off : List Name := []) :
    CommandElabM (Nat × List String × List String × List String) :=
  logging (off := off) do
    let t0 ← IO.monoMsNow
    try elabCommand cmd catch ex => logException ex
    return (← IO.monoMsNow) - t0

/-- At most `n` characters of `s`. -/
def clip (s : String) (n : Nat := 4000) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ " …"

syntax (name := benchModel) "bench_model " str : command

elab_rules : command
  | `(bench_model $p:str) => do
      emit "reading" <| Json.mkObj [("path", toJson p.getString)]
      let (ms, errs, _, _) ← timedElab (← `(command| tamarin_theory_file $p))
      emit "reader" <| Json.mkObj <|
        [("ok", toJson errs.isEmpty), ("ms", toJson ms)] ++
        (match errs with | e :: _ => [("error", toJson (clip e))] | [] => [])

/-- The lemmas `bench_certify` ran in this process, each with the helpers its proof assumed
(name, why). -/
initialize ranLemmas : IO.Ref (Std.HashMap String (Array (String × String))) ← IO.mkRef {}

/-- The theorem `bench_certify` declares for the lemma `lem`: `kind` is `Proofs` for its proof,
`Assumed` for the `sorry` of a helper without one. -/
def harnessName (kind lem : String) : Name :=
  ((`Bench).str kind).str lem

/-- Why the helper `helper`, which no theorem proves, has no proof in this run: from what this
process ran, and from what the runner says of the model's earlier processes. -/
def whyNoProof (helper : String) : CommandElabM String := do
  let opts ← getOptions
  let listed (o : Lean.Option String) := ((o.get opts).splitOn ",").contains helper
  if (← ranLemmas.get).contains helper then return "its proof failed"
  if listed bench.stopped then return "it was stopped at the time limit"
  if listed bench.failed then
    return "it was not run in this process; its proof failed in an earlier process of the model"
  if listed bench.proved then
    return "it was not run in this process; it was proved in an earlier process of the model"
  return "it was not run in this process"

/-- **The helpers of the lemma `lem` that have no proof in this run**, among the statements of
the list `reused`: for each, its name and why.  A statement no theorem proves is declared, under
`harnessName "Assumed"`, with `sorry`; one whose theorem depends on `sorry` is taken with that
theorem.  For each, a warning names the lemma, the helper and why. -/
def assumeHelpers (lem : String) (reused : Name) : CommandElabM (Array (String × String)) := do
  let ps ← liftTermElabM <| Tamalean.Core.Refutation.Checker.peelList (mkConst reused)
  let mut out := #[]
  for p in ps do
    let helper := match p.constName? with
      | some (.str _ s) => s
      | _ => toString p
    match ← liftTermElabM (Tamalean.Core.Refutation.Interactive.theoremProving? p) with
    | none =>
      let why ← whyNoProof helper
      let thm := harnessName "Assumed" helper
      logWarning m!"bench_certify: the lemma `{lem}` reuses `{helper}`, which has no proof \
        without `sorry` in this run: {why}.  It is assumed with `sorry` (`{thm}`)."
      let value := mkApp2 (mkConst ``sorryAx [Level.zero]) p (toExpr false)
      let decl : TheoremVal := { name := thm, levelParams := [], type := p, value }
      liftTermElabM <| addDecl (.thmDecl decl)
      out := out.push (helper, why)
    | some thm =>
      unless (← collectAxioms thm).contains ``sorryAx do continue
      let assumed := thm == harnessName "Assumed" helper
      -- a failed proof: Lean declared the theorem with `sorry` after the error
      let failed := ((← getConstInfo thm).value? (allowOpaque := true)).any (·.hasSorry)
      let why ← if assumed then whyNoProof helper
        else if failed then pure "its proof failed"
        else match (← ranLemmas.get)[helper]? with
          | some hs =>
            if hs.isEmpty then pure "its proof depends on `sorry`"
            else pure s!"its proof reuses lemmas without a proof in this run \
              ({", ".intercalate (hs.map (·.1)).toList})"
          | none => pure "its proof depends on `sorry`"
      let how := if assumed then m!"It is assumed with `sorry` (`{thm}`)."
        else m!"The proof takes it from `{thm}`, which depends on `sorry`."
      logWarning m!"bench_certify: the lemma `{lem}` reuses `{helper}`, which has no proof \
        without `sorry` in this run: {why}.  {how}"
      out := out.push (helper, why)
  return out

syntax (name := benchCertify) "bench_certify " str ident : command

elab_rules : command
  | `(bench_certify $n:str $l:ident) => do
      let name := n.getString
      let only := bench.only.get (← getOptions)
      unless only.isEmpty || (only.splitOn ",").contains name do return
      -- the reader generates the statement; without it there is nothing to prove
      let stmt? ← try some <$> liftCoreM (realizeGlobalConstNoOverload l) catch _ => pure none
      let some stmt := stmt? | do
        emit "lemma" <| Json.mkObj [("name", toJson name), ("ok", toJson false),
          ("ms", toJson (0 : Nat)), ("missing", toJson true),
          ("error", toJson s!"no statement {l.getId}: the reader did not generate it")]
      emit "start" <| Json.mkObj [("name", toJson name)]
      -- the lemmas Tamarin reuses in its proof (no list for a lemma the reader restates)
      let reused := stmt.str "reused"
      let hasList := (← getEnv).contains reused
      let (assumed, _, _, made₀) ← logging (off := [Elab.async.name]) do
        if !hasList then return #[]
        try assumeHelpers name reused catch ex => do logException ex; pure #[]
      let thm := mkIdent (`_root_ ++ harnessName "Proofs" name)
      let cmd ← if hasList then
          `(command| theorem $thm : $l := by certify with $(mkCIdent reused))
        else `(command| theorem $thm : $l := by certify)
      let (ms, errs, infos, made) ← timedElab cmd (off := [Elab.async.name])
      ranLemmas.modify (·.insert name assumed)
      let made := made₀ ++ made
      emit "lemma" <| Json.mkObj <|
        [("name", toJson name), ("ok", toJson errs.isEmpty), ("ms", toJson ms)] ++
        (match errs with | e :: _ => [("error", toJson (clip e))] | [] => []) ++
        (if infos.isEmpty then [] else [("info", toJson (infos.map (clip · 1000)))]) ++
        [("assumes", Json.arr (assumed.map fun (h, why) =>
          Json.mkObj [("name", toJson h), ("why", toJson why)]))] ++
        (if made.isEmpty then [] else [("warning_errors", toJson (made.map (clip · 1000)))])

end Bench
