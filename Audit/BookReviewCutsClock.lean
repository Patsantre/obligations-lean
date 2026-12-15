import Audit.BookReviewCutsAlignment
namespace Obligations.Audit.BookReviewCuts
open IndependentGuarantee IndependentGuarantee.Presentation IndependentGuarantee.Examination
open Surety (Moment)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookExamination
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def dates : Schedule → Option (Nat × Nat)
  | .running _ w => some (w.first,w.last)
  | _ => none

def stable (raw : Filing K P) (t : Moment) (b : BundleValue K P) :=
  ∀ xs, alternatives raw t xs → finish (actual b) xs = actual b

def interval (f : Variation.File K P) (g : Terms K P) (a : Moment) (x y : Nat) :=
  0 < g.reviewDays.getD 5 ∧ g.reviewDays.getD 5 ≤ 30 ∧
    x = a.day+1 ∧ y = f.caseData.calendar.lastDay (a.day+g.reviewDays.getD 5)

theorem clockExact (f : Variation.File K P) (id : K) (t : Moment) (g : Terms K P)
    (raw : Filing K P) (b : BundleValue K P) (m a : Moment) (x y : Nat)
    (sel : selectFiling f id t = .ok raw) (terms : f.originalTerms = .ok g)
    (addr : raw.main.toParty = g.guarantor)
    (ar : raw.requestArrival (.atMoment t) = .ok (.atTime m))
    (ok : bundle raw t = .ok b) (ha : actual b = .atTime a) :
    (schedule f id t).map dates = .ok (some (x,y)) ↔ stable raw t b ∧ interval f g a x y := by
  rw [decide_clock f id t raw g m b sel terms addr ar ok,stable,← robust raw t b ok]
  by_cases s : possible b = actual b
  · rw [if_pos s,ha,interval,← clause]
    cases e : reviewWindow g.reviewDays f.caseData.calendar a <;> simp [period,Except.map,dates,s,e,ha]
  rw [if_neg s]
  simp [s,Except.map]

theorem rawAgreement (f : Variation.File K P) (id : K) (t : Moment) (g : Terms K P)
    (raw : Filing K P) (b : BundleValue K P) (events : List (Examination.Entry K P))
    (r : Report K P) (sel : selectFiling f id t = .ok raw)
    (terms : f.originalTerms = .ok g) (ok : bundle raw t = .ok b)
    (result : examine f id events t = .ok (some r))
    (unchanged : normalized f g id raw b = f) :
    f.claimFiling id t = .ok r.outstanding ∧ f.filingStatus id t = .ok r.documentary := by
  have h := alignedReport f id t g raw b events r sel terms ok result
  unfold aligned at h
  rw [unchanged] at h
  exact h

end Obligations.Audit.BookReviewCuts
