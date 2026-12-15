import Audit.BookPauseCutsNotice
namespace Obligations.Audit.BookPauseCuts
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open BookReviewCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {K P : Type}

def phase (s : Suspension K) (t : Moment) :=
  Variation.byTime s.act.start t = true ∧ t.before s.actualEnd = true ∧
    t.before s.act.cap = true ∧ s.grounds = .justified ∧
    ((s.withinReview = true ∧ s.act.cap.before s.statedEnd = false) ∨
      s.act.disputedEffect = some true)

def consistentRoute (s : Suspension K) (r : Examination.Report K P) :=
  (∀ xs, disposition r (some s) = .refuse xs ↔ r.refusalReasons = xs ∧ xs ≠ []) ∧
  (∀ debt, r.refusalReasons = [] → r.outstanding = some debt →
    (∀ t, disposition r (some s) = .suspended debt t ↔ phase s r.asOf ∧
      (if s.actualEnd.before s.act.cap then s.actualEnd else s.act.cap) = t) ∧
    (r.asOf.before s.act.start = false → r.asOf.before s.act.cap = false →
      phase s s.act.start → disposition r (some s) = .payAfterHold debt))

theorem rules (s : Suspension K) (r : Examination.Report K P) : consistentRoute s r := by
  refine ⟨BookPause.refusal r (some s),?_⟩
  intro d clear due
  constructor
  · intro t
    rw [BookPause.paused r s d t clear due,BookPause.justified,phase]
  intro start cap law
  exact BookSecurityGaps.afterHold r s d clear due start cap law.2.1
    ((BookPause.justified ..).mpr law)

theorem exclusive (s : Suspension K) (r : Examination.Report K P)
    (debt : Obligation P (Transfer K)) (t : Moment)
    (h : disposition r (some s) = .suspended debt t) :
    r.refusalReasons = [] ∧ ¬ ∃ xs, disposition r (some s) = .refuse xs := by
  have no : ¬ ∃ xs, disposition r (some s) = .refuse xs := by simp [h]
  refine ⟨?_,no⟩
  by_cases e : r.refusalReasons = []
  · exact e
  exact False.elim (no ⟨_,((rules s r).1 _).mpr ⟨rfl,e⟩⟩)

def path :=
  checked normal hold now = .ok (some state,[duty 3 now,duty 1 now]) ∧
  result normal hold now = .ok (some (.suspended claim stop)) ∧
  result normal hold stop = .ok (some (.payAfterHold claim)) ∧
  (∀ r, consistentRoute (P := Nat) state r) ∧
  (∀ day, (served day).timeliness later = .timely ↔ day ≤ 37)

theorem verified : path :=
  ⟨duties,balances.2.1,balances.2.2.1,rules state,byDeadline⟩

end Obligations.Audit.BookPauseCuts
