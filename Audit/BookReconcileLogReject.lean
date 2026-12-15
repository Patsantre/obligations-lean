import Audit.BookReconcileLogReplay
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open IndependentGuarantee.Variation (File Recourse)
variable {P : Type} [DecidableEq P] (f : File String P) (m : Recourse String P)
    (d : Dossier String P) (t : Moment)

theorem replayAssessment (as gap bs : List Refund) (a : Refund) :
    assess f m {d with restored := as ++ a::(gap ++ a::bs)} t =
      assess f m {d with restored := as ++ a::(gap ++ bs)} t :=
  sameAssessment f m _ t _ (laterCopy as gap bs a t)

theorem ignoreAssessment (as bs : List Refund) (a : Refund)
    (no : ¬ (through a.2.atTime t ∧ 0 < a.2.amount)) :
    assess f m {d with restored := as ++ a::bs} t =
      assess f m {d with restored := as ++ bs} t :=
  sameAssessment f m _ t _ (invisible as bs a t no)

theorem rejection (ys : List Refund) :
    (¬ ∃ out, restorationRows ys t = .ok out) ↔
      ∃ a ∈ ys, through a.2.atTime t ∧ 0 < a.2.amount ∧
      ∃ b ∈ ys, through b.2.atTime t ∧ 0 < b.2.amount ∧ a.1 = b.1 ∧ a ≠ b := by
  rw [valid_iff]
  simp only [agrees,selected,Classical.not_forall,exists_prop,and_assoc]

end Obligations.Audit.BookReconcileLog
