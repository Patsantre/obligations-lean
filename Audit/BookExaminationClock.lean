import Audit.BookExaminationBundle
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

abbrev selectFiling := examImpl% readFiling
variable [DecidableEq K] [DecidableEq P]
variable (f : Variation.File K P) (id : K) (t : Moment)
    (raw : Filing K P) (g : Terms K P) (received : Moment) (b : BundleValue K P)

def period (days : Option Nat) (cal : Calendar) : Arrival → Except Examination.Issue Examination.Schedule
  | .waiting => .ok .awaiting
  | .unknown => .ok .receiptUnproved
  | .atTime a => (reviewWindow days cal a).map (.running a)

theorem decide_clock
    (selected : selectFiling f id t = .ok raw)
    (terms : f.originalTerms = .ok g) (address : raw.main.toParty = g.guarantor)
    (arrived : raw.requestArrival (.atMoment t) = .ok (.atTime received))
    (ok : bundle raw t = .ok b) :
    schedule f id t = if possible b = actual b then
      period g.reviewDays f.caseData.calendar (actual b) else .error .enclosuresUnproved := by
  unfold selectFiling at selected
  unfold bundle at ok
  unfold schedule
  simp only [selected,terms,Except.mapError,bind,Except.bind,pure,Except.pure,address,
    bne_self_eq_false,Bool.false_eq_true,if_false,arrived,ok]
  unfold possible actual
  split <;> simp_all [period]
  cases a : actual b with
  | waiting | unknown => unfold actual at a; rw [a]
  | atTime u =>
    unfold actual at a
    rw [a]
    cases reviewWindow g.reviewDays f.caseData.calendar u <;> rfl

theorem clause (days : Option Nat) (cal : Calendar) (a : Moment) (x y : Nat) :
    (reviewWindow days cal a).map (fun w => (w.first,w.last)) = .ok (x,y) ↔
      0 < days.getD 5 ∧ days.getD 5 ≤ 30 ∧
        x = a.day + 1 ∧ y = cal.lastDay (a.day + days.getD 5) := by
  by_cases h : 0 < days.getD 5 ∧ days.getD 5 ≤ 30
  · have eq := validReviewDays _ h cal a
    have same : reviewWindow days cal a = reviewWindow (some (days.getD 5)) cal a := by
      cases days <;> rfl
    rw [same,eq]
    simp [h.1,h.2,eq_comm]
  simp [reviewWindow,h,throw,MonadExceptOf.throw,Except.map]
  omega

end Obligations.Audit.BookExamination
