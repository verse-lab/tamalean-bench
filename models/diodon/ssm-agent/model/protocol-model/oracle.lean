import Bench.Guidance

/-!
# `oracle.py`, ported

The oracle of `protocol-model.spthy` (`heuristic: o "./oracle.py"`), each line translated by what
it means into a test on the goal a search move answers (`lines`, the line as a comment).  A goal
gets the priority of the first line it matches, and the lemma is ranked by Tamalean's `O` with
it.  Unlike Tamarin's `o`, `O` orders the goals no line matches by `s`, not by goal number;
`kms_sign_response_unique`, which has no list, is ranked by `s` alone.

Tamarin's goals name the rules' variables, numbering the instances apart (`~x`, `~x.1`, …);
Tamalean's rules keep no names.  So a named variable is the term the model's facts carry at its
place (`carries`), and an unnumbered name is read as the oldest session's, a numbered one as a
later session's.
-/

namespace Bench.Guidance.«diodon/ssm-agent/model/protocol-model»

open Tamalean.Spec Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation
  Tamalean.Engine.Refutation.Checker Tamalean.Engine.Refutation.TamarinRanking Bench.Guidance

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Where the facts carry the names the lines use: the kind (`0` the agent's `~x`, `1` the
client's `~y`, `2` a long-term key `~ltk`, `3` a KMS signing key `~SignKey`) and the argument. -/
def carries (f : String) : Option (Nat × Nat) :=
  if f.startsWith "St_Agent_" then some (0, 7)      -- St_Agent_k( ~RunId, …, logPk, ~x, … )
  else if f.startsWith "Client_S" then some (1, 9)  -- Client_S4 … S7( ~RunId, …, ReaderId, ~y, … )
  else if f == "Ltk" then some (2, 1)               -- !Ltk( $A, ~ltk )
  else if f == "Reader_Init" then some (2, 3)       -- Reader_Init( ~RunId, $ReaderId, …, ~ltk )
  else if f.startsWith "Reader_S" then some (2, 5)  -- Reader_S1 … S3( ~RunId, …, ~ltk, … )
  else if f == "KmsSignKey" then some (3, 2)        -- !KmsSignKey( $KeyOwnerId, $LtkARN, ~SignKey )
  else none

/-- The agent sessions' `~x`, the oldest first. -/
abbrev x (L : OracleLeaf Sig) := L.names 0
/-- The client sessions' `~y`, the oldest first. -/
abbrev y (L : OracleLeaf Sig) := L.names 1
/-- The long-term keys `~ltk`, the oldest first. -/
abbrev ltk (L : OracleLeaf Sig) := L.names 2
/-- The KMS signing keys `~SignKey`. -/
abbrev signKey (L : OracleLeaf Sig) := L.names 3

/-- `'g'^v` with `v` a message variable, or such a variable: a received share whose exponent is
unknown, which Tamarin's rules name `Y` (agent) or `X` (client). -/
def unknownShare (L : OracleLeaf Sig) (t : Sig.GTermPattern) : Bool :=
  msgVar L t || (expG? t).any (msgVar L)

/-- The split of a disjunction with the disjunct `∀ #j. ¬K(<kdf1(s), kdf2(s)>) @ #j`, from the
reused `SharedSecret_is_secret` (any `s`, where Tamarin prints `z`). -/
def secrecyDisjunction : Line Sig := fun _ L g =>
  let secret (d : NNFFormula Sig) : Bool := match d with
    | .allT j (.atom false (.action (.K t) j')) =>
        j == j' && match app? "pair" (L.get.res t) with
          | some [a, b] => match app? "kdf1" a, app? "kdf2" b with
            | some [s], some [s'] => s == s'
            | _, _ => false
          | _ => false
    | _ => false
  match g.disjunction? with
  | some φ => (disjuncts φ).any secret
  | none => false

/-- `oracle.py`'s list for the lemma `lem`, in the script's order; `[]` where it has none. -/
def lines (lem : String) : List (Line Sig) :=
  -- if argv[1] in ['loop_induction_client']:
  if lem == "loop_induction_client" then
    [pat (.premiseWith "Client_S7")]                                  -- 'Client_S7'
  -- elif argv[1] in ['loop_induction_agent']:
  else if lem == "loop_induction_agent" then
    [pat (.premiseWith "St_Agent_10")]                                -- 'St_Agent_10'
  -- elif argv[1] in ['x_is_secret']:
  else if lem == "x_is_secret" then
    [pat (.premiseWith "St_Agent_5"),                                 -- 'St_Agent_5'
     ku fun L t => first (x L) t]                                     -- '!KU( ~x )'
  -- elif argv[1] in ['y_is_secret']:
  else if lem == "y_is_secret" then
    [pat (.premiseWith "Client_S5"),                                  -- 'Client_S5'
     ku fun L t => first (y L) t]                                     -- '!KU( ~y )'
  -- elif argv[1] in ['AgentSendEncryptedSessionKey_is_unique']:
  else if lem == "AgentSendEncryptedSessionKey_is_unique" then
    [pat (.premiseWith "St_Agent_8")]                                 -- 'St_Agent_8'
  -- elif argv[1] in ['SharedSecret_is_secret','injectiveagreement_agent','injectiveagreement_client']:
  else if lem == "SharedSecret_is_secret" || lem == "injectiveagreement_agent" ||
      lem == "injectiveagreement_client" then
    ([-- '!KU( ~x )'
     ku fun L t => first (x L) t,
     -- '!KU( ~y )'
     ku fun L t => first (y L) t,
     -- re.compile(r'!KU\( kdf1\(\'g\'\^\(~?[xy]\*~?[xy]\)\) \)')
     -- (both factors the oldest sessions' ephemerals; a message variable there is a received
     -- share's exponent, which Tamarin names `Y`/`X`, so the regex's `x`, `y` never match it)
     kuNorm fun L t => match app? "kdf1" t with
       | some [u] => (expG? u).any fun e =>
           let fs := factors e
           fs.length == 2 && fs.all fun a => first (x L) a || first (y L) a
       | _ => false,
     -- re.compile(r'!KU\( \'g\'\^\(~[xy]\*')  (a factor `~x`/`~y`, wherever it sorts)
     kuNorm fun L t => (expG? t).any (productWith fun a => first (x L) a || first (y L) a),
     -- '!KU( \'g\'^inv(~x) )'
     kuNorm fun L t => (expG? t).any fun e => (app? "inv" e).any fun as => as.any (first (x L)),
     -- '!KU( \'g\'^inv(~y) )'
     kuNorm fun L t => (expG? t).any fun e => (app? "inv" e).any fun as => as.any (first (y L)),
     -- re.compile(r'!KU\( \'g\'\^\(.*inv\(.*\)\)')
     kuNorm fun _ t => (expG? t).any (productWith fun a => (app? "inv" a).isSome),
     -- '!KU( ~ltk )'
     ku fun L t => first (ltk L) t,
     -- '!KU( ~x.'
     ku fun L t => later (x L) t,
     -- '!KU( ~y.'
     ku fun L t => later (y L) t,
     -- '(∀ #j. (K( <kdf1(z), kdf2(z)> ) @ #j) ⇒ ⊥)', # secrecy lemma
     secrecyDisjunction,
     -- 'St_Agent_9'
     pat (.premiseWith "St_Agent_9"),
     -- 'Client_S6'
     pat (.premiseWith "Client_S6"),
     -- '<\'SignResponse\''  (any premise with the message, not only `In_KMS`)
     premiseArg (tagged "SignResponse"),
     -- '\'VerifyResponse\''
     premiseArg (· == .const "VerifyResponse"),
     -- '<\'VerifyRequest\''
     premiseArg (tagged "VerifyRequest"),
     -- '<\'SignRequest\''
     premiseArg (tagged "SignRequest")] : List (Line Sig)) ++
    -- '!KU( senc(<\'HandshakeCompletePayload\'' if argv[1] in ['SharedSecret_is_secret'] else None,
    (if lem == "SharedSecret_is_secret" then
      [kuNorm fun _ t => match app? "senc" t with
        | some [m, _] => tagged "HandshakeCompletePayload" m
        | _ => false]
     else [] : List (Line Sig)) ++
    ([-- '!KU( sign(<Y,'  (the agent signs `<Y, $AgentId>`, a pair)
     kuNorm fun L t => (signed? t).any fun (s, k) => unknownShare L s && k == 2,
     -- '!KU( sign(<X,'  (the client signs `<X, ReaderId, $ClientId>`, a triple)
     kuNorm fun L t => (signed? t).any fun (s, k) => unknownShare L s && k == 3,
     -- '!KU( ~SignKey'
     ku fun L t => (signKey L).contains t,
     -- '!KU( sign(<\'g\'^(~x*'  (a factor `~x`, wherever it sorts)
     kuNorm fun L t => (signed? t).any fun (s, _) => (expG? s).any (productWith (first (x L)))]
      : List (Line Sig)) ++
    -- '!KU( sign(<\'g\'^x,' if argv[1] in ['injectiveagreement_client'] else None,
    (if lem == "injectiveagreement_client" then
      [kuNorm fun L t => (signed? t).any fun (s, _) => (expG? s).any (msgVar L)]
     else [] : List (Line Sig)) ++
    -- 'splitEqs(',
    ([splitEqs] : List (Line Sig))
  else []

/-- **Tamalean's `O` with `oracle.py`.** -/
def oracle (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Heuristic Sig :=
  (Heuristic.tamarinSmart registry (oracle := some (linesOracle registry carries lines))).withName
    "O with the port of oracle.py"

end Bench.Guidance.«diodon/ssm-agent/model/protocol-model»
