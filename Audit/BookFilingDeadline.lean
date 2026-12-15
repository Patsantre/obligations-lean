import Audit.BookFilingReasons
namespace Obligations.Audit.BookFiling
open IndependentGuarantee IndependentGuarantee.Presentation
open Surety (Moment)
variable {K P : Type}

theorem timely (p : Policy K) (last : Nat) (t : Moment) :
    p.withinDeadline last t = true ↔ t.day < last ∨
      t.day = last ∧ ∀ n, p.lastOrdinal = some n → t.withinDay ≤ n := by
  cases h : p.lastOrdinal <;> simp [Policy.withinDeadline,h]

theorem complete_at (p : Policy K) (last : Nat) (t : Moment) (a : Arrival) (u v : Moment) :
    p.atFiling last t a = .complete u v ↔
      p.withinDeadline last t = true ∧ t = u ∧ a = .atTime v := by
  cases h : p.withinDeadline last t <;> cases a <;> simp [Policy.atFiling,h]

variable [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1000000

theorem formal (g : Terms K P) (c : IndependentGuarantee.Case K P) (f : Filing K P)
    (times : Times) (asOf : Commencement.When) (t u v : Moment)
    (filed : c.filedAt f g.presentation times asOf = .ok (.atTime t)) :
    g.assessPresentation c f (.assembled times) asOf = .ok (.complete u v) ↔
      f.main.guarantee = g.id ∧ f.subject = g.subject ∧ f.main.toParty = g.guarantor ∧
      f.ground = g.callEvent ∧ f.main.fromParty = g.beneficiary ∧
      ∃ w, c.windowAt g (.atMoment t) = .ok (some w) ∧
        g.presentation.withinDeadline w.last t = true ∧ t = u ∧ times.arrived = .atTime v := by
  by_cases a : f.main.guarantee = g.id
  case neg => simp [Terms.assessPresentation,a,pure,Except.pure,bind,Except.bind]
  by_cases b : f.subject = g.subject
  case neg => simp [Terms.assessPresentation,a,b,pure,Except.pure,bind,Except.bind]
  by_cases d : f.main.toParty = g.guarantor
  case neg => simp [Terms.assessPresentation,a,b,d,pure,Except.pure,bind,Except.bind]
  by_cases e : f.ground = g.callEvent
  case neg => simp [Terms.assessPresentation,a,b,d,e,pure,Except.pure,bind,Except.bind]
  by_cases r : f.main.fromParty = g.beneficiary
  case neg => simp [Terms.assessPresentation,a,b,d,e,r,filed,pure,Except.pure,bind,Except.bind]
  cases w : c.windowAt g (.atMoment t) with
  | error => simp [Terms.assessPresentation,a,b,d,e,r,filed,w,pure,Except.pure,bind,Except.bind]
  | ok window =>
    cases window <;>
      simp [Terms.assessPresentation,a,b,d,e,r,filed,w,pure,Except.pure,bind,Except.bind,complete_at]

end Obligations.Audit.BookFiling
