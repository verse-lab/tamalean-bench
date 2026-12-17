import Tamalean

/-!
# The ports of the models' guidance: the shared part

A model's ports sit next to it in `models/<id>/`: `oracle.lean` ports its oracle as a
`GoalOracle` ranked by Tamalean's `O`, `marks.lean` lists its `[+]` premises.  This file has what
every port uses: the marks' ranking (`smartMarked`), the tests an oracle's lines are made of, and
the choice of a ranking per lemma (`byLemma`), which the generated module `Bench/<id>.lean` uses.
-/

namespace Bench.Guidance

open Tamalean.Spec Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation
  Tamalean.Engine.Refutation.Checker Tamalean.Engine.Refutation.Search
  Tamalean.Engine.Refutation.TamarinRanking

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Tamarin's `s` with the model's `[+]` premises -/

/-- The candidate `c` solves premise `(rule, position)` of a node that `first` lists. -/
def marked (first : List (String × Nat)) (ctx : Ctx Sig) (c : Candidate Sig) : Bool :=
  match c.move with
  | .solvePremise t l => (nodesAt ctx t).any fun (n : Checker.Node Sig) =>
      first.contains (n.rule.rule.name, l)
  | _ => false

/-- The smart ranking's keys, with the premises `first` in the class of a fact named `F_…`. -/
def markKeys (first : List (String × Nat)) (ctx : Ctx Sig) (cs : List (Candidate Sig))
    (ks : List (List Int)) : List (List Int) :=
  (cs.zip ks).map fun (c, key) =>
    if marked first ctx c && key.getD 3 0 < -3 then key.set 3 (-3) else key

/-- **Tamarin's `s` with the model's `[+]` premises** (`first`: rule name, premise position),
which the reader does not keep: a marked premise ranks as a fact named `F_…` does
(`isSolveFirstFact`). -/
def smartMarked (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (first : List (String × Nat)) : Heuristic Sig :=
  let s := Heuristic.tamarinSmart registry
  { s with
    name := "Tamarin's s with the model's [+] premises"
    keys := s.keys.map fun k => fun info cs => markKeys first info.ctx cs (k info cs) }

/-! ## Terms, as an oracle's lines read them -/

/-- The arguments of `t` where it applies the symbol `f`. -/
def app? (f : String) : Sig.GTermPattern → Option (List Sig.GTermPattern)
  | .func g args => if Sig.funName g == f then some args else none
  | _ => none

/-- The exponent `e` of `t = 'g'^e`. -/
def expG? (t : Sig.GTermPattern) : Option Sig.GTermPattern :=
  match app? "exp" t with
  | some [.const "g", e] => some e
  | _ => none

/-- The factors of a product, `[t]` for any other term. -/
partial def factors (t : Sig.GTermPattern) : List Sig.GTermPattern :=
  match app? "mult" t with
  | some args => args.flatMap factors
  | none => [t]

/-- `e` is a product of two factors or more, one of which satisfies `p`. -/
def productWith (p : Sig.GTermPattern → Bool) (e : Sig.GTermPattern) : Bool :=
  let fs := factors e
  fs.length ≥ 2 && fs.any p

/-- The elements of a tuple `<a, b, …>`, `[t]` for a term that is no pair. -/
partial def elems (t : Sig.GTermPattern) : List Sig.GTermPattern :=
  match app? "pair" t with
  | some [a, rest] => a :: elems rest
  | _ => [t]

/-- `t = sign(<s, …>, k)`: the first element `s` of the signed tuple, and the tuple's length. -/
def signed? (t : Sig.GTermPattern) : Option (Sig.GTermPattern × Nat) :=
  match app? "sign" t with
  | some [m, _] => match elems m with
    | s :: rest@(_ :: _) => some (s, rest.length + 1)
    | _ => none
  | _ => none

/-- `t = <'c', …>`: a message tagged with the public name `'c'`. -/
def tagged (c : String) (t : Sig.GTermPattern) : Bool :=
  match app? "pair" t with
  | some [.const c', _] => c' == c
  | _ => false

/-- The disjuncts of a disjunction. -/
def disjuncts : NNFFormula Sig → List (NNFFormula Sig)
  | .or a b => disjuncts a ++ disjuncts b
  | φ => [φ]

/-- `t` is the first of `ts`: the oldest session's name, which Tamarin prints unnumbered. -/
def first (ts : List Sig.GTermPattern) (t : Sig.GTermPattern) : Bool := ts.head? == some t

/-- `t` is one of `ts` but the first: a later session's name, which Tamarin numbers (`~x.1`). -/
def later (ts : List Sig.GTermPattern) (t : Sig.GTermPattern) : Bool := ts.tail.contains t

/-! ## An oracle's lines -/

/-- **A leaf as an oracle's lines read it.** -/
structure OracleLeaf (Sig : GProtocolSignature) where
  /-- A term with the leaf's definitions substituted, as `SmartGoal.ku` is. -/
  res : Sig.GTermPattern → Sig.GTermPattern
  /-- A term in normal form, as Tamarin prints it. -/
  norm : Sig.GTermPattern → Sig.GTermPattern
  /-- The metavariables the leaf makes fresh. -/
  fresh : Thunk (List TermMetaId)
  /-- The terms the facts carry where `carries` points, with their kind, the oldest node's first. -/
  carried : List (Nat × Sig.GTermPattern)

/-- The leaf `ctx`; `carries` maps a fact's name to the kind of term it carries and the argument
that carries it. -/
def OracleLeaf.of (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (carries : String → Option (Nat × Nat)) (ctx : Ctx Sig) : OracleLeaf Sig :=
  let rc := readCtx ctx
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  let res := resolveN defs n
  -- a context has its newest constraint in front
  let found := ctx.reverse.foldl (init := (#[] : Array (Nat × Sig.GTermPattern))) fun acc c =>
    match c with
    | .node _ nd => (nd.rule.rule.premises ++ nd.rule.rule.conclusions).foldl (init := acc)
        fun acc F => match F with
        | .ProtoFact f args => match carries (Sig.factName f) with
          | some (k, pos) => match args[pos]? with
            | some t =>
                let e := (k, res (t.subst nd.σ))
                if acc.contains e then acc else acc.push e
            | none => acc
          | none => acc
        | _ => acc
    | _ => acc
  { res, norm := normNodeTerm registry.theory, fresh := Thunk.mk fun _ => freshMetasR defs n rc,
    carried := found.toList }

/-- The terms of kind `k` the leaf's facts carry, the oldest first. -/
def OracleLeaf.names (L : OracleLeaf Sig) (k : Nat) : List Sig.GTermPattern :=
  L.carried.filterMap fun (k', t) => if k' == k then some t else none

/-- `t` is a metavariable the leaf does not make fresh: a message variable. -/
def msgVar (L : OracleLeaf Sig) : Sig.GTermPattern → Bool
  | .metaVar m => !L.fresh.get.contains m
  | _ => false

/-- **A line of an oracle**: a test of the goal `g` at the leaf. -/
abbrev Line (Sig : GProtocolSignature) :=
  LeafInfo Sig → Thunk (OracleLeaf Sig) → SmartGoal Sig → Bool

/-- A line on the goal `!KU( t )`, `t` after the leaf's definitions. -/
def ku (p : OracleLeaf Sig → Sig.GTermPattern → Bool) : Line Sig := fun _ L g =>
  match g.ku with
  | some t => p L.get t
  | none => false

/-- A line on the goal `!KU( t )`, `t` in normal form. -/
def kuNorm (p : OracleLeaf Sig → Sig.GTermPattern → Bool) : Line Sig := fun _ L g =>
  match g.ku with
  | some t => p L.get (L.get.norm t)
  | none => false

/-- A line that is one of Tamalean's goal patterns. -/
def pat (q : GoalPattern) : Line Sig := fun info _ g => q.test info g

/-- A line on a premise goal: some argument of the premise satisfies `p`, a metavariable after
the leaf's definitions. -/
def premiseArg (p : Sig.GTermPattern → Bool) : Line Sig := fun info L g =>
  match g.candidate.move with
  | .solvePremise t l =>
      match (nodesAt info.ctx t).findSome? fun (n : Checker.Node Sig) => n.premise? l with
      | some (.ProtoFact _ args) =>
          args.any p || args.any fun a => match a with
            | .metaVar _ => p (L.get.res a)
            | _ => false
      | _ => false
  | _ => false

/-- A line on the split of an equation (`splitEqs`). -/
def splitEqs : Line Sig := fun _ _ g => g.candidate.view == .split

/-- **An oracle of lines**: a goal's priority is that of the first line of `lines info.lemma` it
matches, an earlier line a higher priority. -/
def linesOracle (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (carries : String → Option (Nat × Nat)) (lines : String → List (Line Sig)) :
    GoalOracle Sig := fun info g =>
  let ls := lines info.lemma
  if ls.isEmpty then none else
  let L := Thunk.mk fun _ => OracleLeaf.of registry carries info.ctx
  (ls.findIdx? fun l => l info L g).map (ls.length - ·)

/-! ## A ranking per lemma -/

/-- **Tamarin's choice of a ranking per lemma** (`selectHeuristic`): the leaf's lemma
(`LeafInfo.lemma`) is ranked by its ranking in `hs`, any other lemma by `dflt`.  All are variants
of `Heuristic.tamarinSmart`, so the result takes each setting any of them has. -/
def byLemma (hs : List (String × Heuristic Sig)) (dflt : Heuristic Sig) : Heuristic Sig :=
  { dflt with
    name := "Tamarin's ranking of each lemma"
    keys := some fun info cs =>
      let h := (hs.lookup info.lemma).getD dflt
      match h.keys with
      | some k => k info cs
      | none => cs.map fun c => [-(c.order : Int)]
    acrossTiers := hs.any (·.2.acrossTiers) || dflt.acrossTiers
    readsSources := hs.any (·.2.readsSources) || dflt.readsSources
    readsSourceCases := hs.any (·.2.readsSourceCases) || dflt.readsSourceCases }

end Bench.Guidance
