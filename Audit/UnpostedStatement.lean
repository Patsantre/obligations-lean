import Audit.AssessmentReady
import Audit.StatementComplete

namespace Obligations.Audit.UnpostedStatement
open AssignedSetoff AssignedSlices AssignedCoverage
variable {P I : Type} [DecidableEq P] [DecidableEq I]

/-- Исходные данные берутся на дату доставки. Успех расчёта зачёта
и доступность выписок не входят в предпосылки. -/
theorem statement (a : AssignedBar.Input P I) (date : AssignedBar.delivered a)
    (ok : AssessmentReady.compatible a.history.price a.history.other a.history.basis a.history.notice)
    (s) (state : a.history.price.chain.atTime a.cut = .ok s)
    (g d) (snap : a.history.price.snapshot a.cut = .ok (g,d))
    (skip : g = none ∨ a.history.notice.recipient ≠ s.account.holder ∨
      (!a.history.basis.established ||
       a.history.notice.declarant != a.history.price.chain.base.claim.debtor ||
       a.history.notice.active.target.debtor != a.history.price.chain.base.claim.creditor ||
       a.history.notice.active.target.creditor != a.history.price.chain.base.claim.debtor ||
       a.history.notice.limit == some 0) = true) :
    ∃ r : Result P, r.ledger.entries = [] ∧ r.applied = 0 ∧
      ∀ mode : AssignedBar.Mode, let input := {a with reading := mode};
        AssignedBar.produced input r ∧ ∃ report,
          AssignedSlices.read input r = .ok report ∧ CoveredStatement.report input r = some report ∧
          priceRead input r = .ok (r.retained + r.holderBefore) ∧ CoveredStatement.exact r report := by
  obtain ⟨r,empty,run⟩ := AssessmentReady.unchanged _ _ _ _ _ date.1 ok s state g d snap skip
  have zero : r.applied = 0 := by simp [Result.applied,Setoff.Result.applied,empty]
  refine ⟨r,empty,zero,?_⟩
  intro mode
  let input := {a with reading := mode}
  have success : AssignedBar.produced input r := run mode.1 a.history.awareness mode.2
  obtain ⟨report,h,agrees,_,exactReport⟩ := StatementComplete.statement input r date success
  refine ⟨success,report,h,agrees,?_,exactReport⟩
  simpa [Result.holderRemaining,zero] using StatementComplete.price input r date success

end Obligations.Audit.UnpostedStatement
