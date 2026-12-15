import Audit.BookReconcileLogAmounts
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
variable {K P : Type} [DecidableEq K] [DecidableEq P]
    (f : File K P) (m : Recourse K P) (d : Dossier K P) (t : Moment)

theorem sameAssessment (ys : List (K × Restoration K))
    (same : restorationRows d.restored t = restorationRows ys t) :
    assess f m d t = assess f m {d with restored := ys} t := by
  unfold assess
  simp only [same]

end Obligations.Audit.BookReconcileLog
