import Audit.BookPayerOffer
import Obligations.PerformanceActors
namespace Obligations.Audit.BookPayer
open Consistency Composition

open ThirdPartyPayment DefectiveDelivery PerformanceActors
variable {K P I : Type} {s : Sale P I} (c : DeliveryCase s)

/-- Изолированное прочтение последней цитаты на с. 62 без связи со ст. 403. -/
def literal := if c.hasDefect then some c.performer else none

theorem isolated_difference :
    literal c ≠ c.forDefect ↔ c.hasDefect = true ∧
      c.entrustment ≠ .absent ∧ c.statutoryPerformerLiability = false := by
  cases h : c.hasDefect <;> cases a : c.entrustment <;> cases b : c.statutoryPerformerLiability <;>
    simp [literal,DeliveryCase.forDefect,h,respondent,a,b,Sale.delivery,c.notSeller]

theorem separate_claims :
    (c.forDefect = some c.performer ∧ c.forOwnDelay = some s.seller) ↔
      c.hasDefect = true ∧ (c.entrustment = .absent ∨ c.statutoryPerformerLiability = true) ∧
      c.dueDay < c.deliveredOn ∧ c.ownDelayAttributableToSeller = true := by
  cases h : c.hasDefect <;> cases a : c.entrustment <;> cases b : c.statutoryPerformerLiability <;>
    simp [DeliveryCase.forOwnDelay,DeliveryCase.forDefect,h,respondent,a,b,Sale.delivery,Ne.symm c.notSeller]

variable [DecidableEq K] [DecidableEq P] (x : Conduct K P) (cut known : Surety.Moment)
  (out : Attribution K P)

theorem staff_excluded (staff : x.service.role = .employee)
    (ok : x.resolve cut known = .ok (some out)) (different : x.performer ≠ x.ref.debtor) :
    out.claim.debtor ≠ x.performer := by
  rw [employeeKeepsClaim x cut known out staff ok]
  exact Ne.symm different

theorem initiative (role : x.service.role = .thirdParty .absent)
    (ok : x.resolve cut known = .ok (some out)) :
    x.defectiveNonmoneyProvided.atTime known = some true ∧
    out.claim.debtor = x.performer ∧ out.ground = .voluntaryDefect := by
  simp [Conduct.resolve,role,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw,respondent] at ok
  repeat' split at ok
  all_goals first | contradiction | simp_all
  subst out
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookPayer
