import Audit.BookDoubtNotices
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

open BeneficiaryLiability
def afterReview (gs : List Basis) (t : Moment) :=
  (assess file BookExpenseLink.recourse
    (BookAnnex.dossier gs (some ⟨15,35,0⟩) 3 7 (.attributable doc) (.attributable doc)) t).map
    (fun z => (z.bankBalance,z.principalBalance))

theorem undecided (gs : List Basis) :
    afterReview gs start = .error .findingUnknown ∧
    afterReview gs ⟨15,2⟩ = .error .findingUnknown := by exact ⟨rfl,rfl⟩

theorem laterConfirmed :
    route late (some true) start = .ok (some (.ordinary (.underReview debt))) ∧
    afterReview [doc] ⟨16,1⟩ = .ok (18,42) := by exact ⟨tooLate,rfl⟩

theorem laterRejected :
    route early (some true) start = .ok (some (.suspended debt resume)) ∧
    afterReview [] ⟨16,1⟩ = .ok (0,0) := by exact ⟨pause,rfl⟩

theorem missingAttachment :
    (suspensionAt (BookBank.file ledger105 true) (plan early (some true)) start).map
       (fun s => s.map (fun a => a.authority start)) = .ok (some .unjustified) ∧
    assess (BookBank.file ledger105 true) BookExpenseLink.recourse
      (BookAnnex.dossier [doc] none 0 0 .unrelated .unrelated) BookBankGap.actual.cut =
        .error .conductUnproved := by exact ⟨rfl,BookAnnex.missing⟩

end Obligations.Audit.BookDoubt
