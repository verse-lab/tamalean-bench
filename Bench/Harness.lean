import Tamalean.Core
import Tamalean.Theories

/-!
# The benchmark's harness

The modules `scripts/gen_lean.py` generates, one per model, are plain Tamalean: the model read by
`tamarin_theory_file`; where the model gives Tamarin's search guidance that the benchmark has
ported, a `DefaultHeuristic` instance with that port (`Bench/Guidance.lean`); and its lemmas
proved by `certify_theory NAME 1000`, as `tamarin-prover --prove` proves the file, with
`tamalean.timing`'s line per command, which `scripts/run_lean.py` reads.  This file adds the one
command they need that Tamalean does not have.

`bench_certify_theory NAME 1000 except [l, …]` elaborates what `certify_theory NAME 1000`
elaborates (Tamalean's own list of commands, `certifyTheoryCommands`), but proves no lemma of the
list.  Where another command needs a theorem of such a lemma (a later lemma reuses it, or it is a
`[sources]` lemma and the table it refines is made), the theorem is declared with `sorry`, which
Lean reports: the lemma is taken as given, as `tamarin-prover --prove=l` takes the lemmas it
does not prove (`proveTheory`, `lib/theory/src/CloseRule.hs:178-197`: a lemma the selector leaves
out keeps its `sorry` proof, and later lemmas still reuse it, `mkSystem`, `:200-222`).  A lemma of
the list that no command needs is left out.  The generated modules never use it:
`scripts/run_lean.py` does, which stops a lemma at its time limit and runs the model again for the
lemmas after it, in a copy of the module whose last command leaves out the lemmas already run
(and `--retime`, which times again only the lemmas that ended with a verdict).

It offers its commands as "Try this", as `certify_theory` does.
-/

namespace Bench

open Lean Elab Command Tamalean.Core.Frontend.Spthy

/-- `bench_certify_theory NAME [fuel] except [l, …]` — `certify_theory NAME [fuel]` without
proving the lemmas `l, …`: each is declared with `sorry` where a later command needs its theorem,
and left out otherwise.  See `Bench/Harness.lean`. -/
syntax (name := benchCertifyTheory) "bench_certify_theory " ident (ppSpace num)?
  " except " "[" ident,* "]" : command

/-- **The commands of `certify_theory`, without proving the lemmas `skip`**: a lemma of `skip`
that a lemma not in `skip` reuses, or a `[sources]` lemma where the table is made, declared with
`sorry`; any other lemma of `skip` left out. -/
def commandsExcept (env : Environment) (ns : Name) (thy : TheoryInfo) (fuel? : Option Nat)
    (skip : List String) : Array String :=
  let cmds := certifyTheoryCommands env ns thy fuel?
  let tableMade := cmds.any (·.startsWith "source_table ")
  let reusedByRun := thy.lemmas.toList.flatMap fun l =>
    if skip.contains l.name then [] else (l.reused.getD #[]).toList
  let isSource (l : LemmaInfo) := l.sources && !l.existsTrace
  let needed (l : LemmaInfo) := reusedByRun.contains l.name || (isSource l && tableMade)
  cmds.filterMap fun c =>
    match thy.lemmas.find? fun l => skip.contains l.name &&
        c.startsWith s!"theorem {identText env l.name} : " with
    | none => some c
    | some l =>
      if needed l then
        match c.splitOn " := by" with
        | head :: _ => some s!"{head} := by\n  sorry"
        | [] => some c
      else none

elab_rules : command
  | `(bench_certify_theory $T:ident $[$fuel?:num]? except [$ls,*]) => do
      let env ← getEnv
      let ns ← getCurrNamespace
      let some thy := theoryNamed? env ns T.getId
        | throwError "bench_certify_theory: no theory `{T.getId}` that `tamarin_theory_file` read"
      let names := thy.lemmas.toList.map (·.name)
      let skip ← ls.getElems.toList.mapM fun l => do
        let n := l.getId.toString (escape := false)
        unless names.contains n do
          throwErrorAt l "bench_certify_theory: the theory `{thy.name}` has no lemma `{n}`"
        pure n
      let cmds := commandsExcept env ns thy (fuel?.map (·.getNat)) skip
      let ref ← getRef
      liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion ref
        { suggestion := .string ("\n".intercalate cmds.toList) }
      -- as `certify_theory`: each command in turn, an error logged and the next one run; under
      -- `tamalean.timing`, one after the other (`Elab.async` off)
      let timed := match Tamalean.Timing.wanted (← getOptions) with
        | .ok w => w.any
        | .error _ => false
      let info := SourceInfo.fromRef ref
      withScope (fun sc => if timed then { sc with opts := Elab.async.set sc.opts false } else sc) do
        for c in cmds do
          match Parser.runParserCategory (← getEnv) `command c "<bench_certify_theory>" with
          | .error e => throwError "bench_certify_theory: could not read the command\n{c}\nerror: {e}"
          | .ok stx =>
            try elabCommand (withInfo info stx)
            catch e => logException e

end Bench
