import Audit.BookEarliestTests
import Obligations.SubsidiaryClaimExamples
namespace Obligations.Audit.BookSecondary
open Subsidiary
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

set_option maxHeartbeats 600000
theorem external (c : Case K P) (cut known : Moment) (p : Position)
    (ok : c.position cut known = .ok p) :
    p.opened ≤ p.primary ∧ p.direct + p.againstAdditional ≤ p.opened ∧
    (c.procedure = .common → p.direct + p.againstAdditional = p.opened) := by
  cases proc : c.procedure <;>
    simp only [Case.position,proc,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' first | contradiction | split at ok | (cases ok; simp <;> omega)

end Obligations.Audit.BookSecondary
