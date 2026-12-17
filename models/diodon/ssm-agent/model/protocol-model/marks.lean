import Bench.Guidance

/-!
# The `[+]` premises of `protocol-model.spthy`

Tamalean's reader keeps no marks, so the model's `[+]` premises are listed here, for the lemmas
ranked by `heuristic=s`.  The 3 marks on `Out_KMS` conclusions (lines 64, 92, 102) play no part
in Tamarin's ranking and are not listed.
-/

namespace Bench.Guidance.«diodon/ssm-agent/model/protocol-model»

open Tamalean.Spec Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation Bench.Guidance

/-- The marked premises: the rule and the premise's position (from 0), with the model's line. -/
def marks : List (String × Nat) :=
  [("Agent_RecvSignResponse", 1),                         -- line 67
   ("Agent_RecvVerifyResponse", 1),                       -- line 95
   ("Agent_RecvSessionKeySignResponse", 1),               -- line 105
   ("Client_RecvVerifyResponse", 1),                      -- line 173
   ("Client_RecvSignResponse", 1),                        -- line 183
   ("KMS_RecvSignRequest", 2),                            -- line 239
   ("KMS_RecvVerifyRequest", 2),                          -- line 249
   ("Reader_RecvEncryptedSessionKeyVerifyResponse", 1)]   -- line 277

/-- **Tamarin's smart ranking `s` with the model's `[+]` premises.** -/
def smart {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Heuristic Sig :=
  smartMarked registry marks

end Bench.Guidance.«diodon/ssm-agent/model/protocol-model»
