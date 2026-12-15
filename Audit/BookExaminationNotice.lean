import Audit.BookExaminationClock
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

abbrev duty := examImpl% noticeDuty
abbrev first := examImpl% earlier
def handles (act : Examination.Task) (m : Moment) (x : Notice K P) :=
  Variation.byTime m x.atTime && x.actions.contains act

def record (act : Examination.Task) (m : Moment) (a : Option Moment) (x : Notice K P) :=
  if handles act m x then some (a.elim x.atTime (first x.atTime)) else a

theorem none_iff (act : Examination.Task) (m : Moment) (xs : List (Notice K P))
    (a : Option Moment) :
    xs.foldl (record act m) a = none ↔ a = none ∧
      ∀ x ∈ xs, handles act m x = false := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl,ih]
    cases e : handles act m x <;> simp [record,e]

theorem outstanding (act : Examination.Task) (m : Moment) (xs : List (Notice K P)) :
    (duty xs act m).doneAt ≠ none ↔
      ∃ x ∈ xs, Variation.byTime m x.atTime = true ∧ act ∈ x.actions := by
  change ¬xs.foldl (record act m) none = none ↔ _
  rw [none_iff]
  simp [handles,BookAutonomy.membership]

theorem immediate (m t : Moment) (h : Variation.byTime m t = true)
    (last : Option Moment) : promptnessFrom m (some m) t last = .timely := by
  simp [Variation.byTime] at h
  simp [promptnessFrom,Option.filter,Variation.byTime,h]

theorem no_cutoff (m t : Moment) (h : Variation.byTime m t = true) :
    promptnessFrom m none t none = .needsFacts := by
  simp [Variation.byTime] at h
  simp [promptnessFrom,Option.filter,h]

theorem payment (r : Report K P) (claim : Obligation P (Transfer K)) :
    r.payment = .payOnRecognition claim ↔ r.outstanding = some claim ∧
      r.asOf.day ≤ r.period.last ∧ r.decisions.recognizedAt.isSome = true := by
  cases h : r.outstanding <;> simp [Report.payment,h]
  split
  · simp_all; omega
  split <;> simp_all <;> omega

end Obligations.Audit.BookExamination
