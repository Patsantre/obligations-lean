import Audit.BookStrictDates
namespace Obligations.Audit.BookSetoffNotice
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookStrict
variable {P : Type} [DecidableEq P] (x : Input P)

theorem amount (b : Option Moment) :
    eligible .sarbash2016 x.notice x.counter x.basis x.cut b =
      if b.any (fun t => !x.basis.before t) then .ok 0
      else eligible .inclusive322 x.notice x.counter x.basis x.cut b := by
  cases h : b.any (fun t => !x.basis.before t) <;> simp [eligible,h] <;> rfl

theorem journal (b : Option Moment) :
    recorded x .sarbash2016 b = strict x b := by
  unfold strict recorded postAtBoundary
  rw [amount]
  split
  · simp [bind,Except.bind,activePortion,intersect,pure,Except.pure]
  · rfl

theorem coincident (b : Option Moment) :
    recorded x .sarbash2016 b ≠ recorded x .inclusive322 b ↔
      b = some x.basis ∧ recorded x .inclusive322 b ≠ .ok x.prior := by
  rw [journal,comparison]
  by_cases h : b = some x.basis <;> simp [h,eq_comm]

theorem uncertain (dates : ClaimTransfer.Defences.NoticeDates) (a b : Setoff.Result P)
    (one : recorded x .sarbash2016 dates.certain = .ok a)
    (two : recorded x .sarbash2016 dates.earliestPossible = .ok b)
    (valid : lawful x x.prior) :
    review x dates valid = if b.entries = a.entries then .ok a else .error (.notice .delivery) :=
  review_exact x dates a b ((journal ..).symm.trans one) ((journal ..).symm.trans two) valid
end Obligations.Audit.BookSetoffNotice
