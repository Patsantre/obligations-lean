import Audit.BookAnnexLink
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def totals (f : Variation.File String String) :=
  (f.performanceRecovery recourse actual.cut).map fun z =>
    (z.regular,z.bySeparatePermission,z.repaid,
      z.outlays.map fun t => (t.demand,t.paid,t.reimbursable))

theorem recovery :
    totals file = .ok (400,20,420,[("т",450,420)]) ∧
    totals (BookBank.file ledger105 true) = .ok (400,20,420,[("т",450,420)]) := by
  exact ⟨rfl,rfl⟩

theorem appearance :
    file.filingStatus "т" actual.cut = .ok (.complete ⟨12,1⟩ ⟨13,1⟩) ∧
    (BookBank.file ledger105 true).filingStatus "т" actual.cut =
      .ok (.complete ⟨12,1⟩ ⟨13,1⟩) := by exact ⟨rfl,rfl⟩

end Obligations.Audit.BookAnnex
