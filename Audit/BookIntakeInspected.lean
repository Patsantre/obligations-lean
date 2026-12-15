import Audit.BookIntakeDispatch
import Audit.BookIntakeHold
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open IndependentGuarantee BookBank
open IndependentGuarantee.GuaranteeResponse IndependentGuarantee.GuarantorLiability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (v : Award String Party)


@[noinline, nospecialize] def bankPosition (f : Variation.File Id Party) (key : Id) (t : Moment) :=
  Termination.position f key t

def inspection :=
  dispatchTest l candidate &&
  decide (0 < BookBank.charged l ∧
    (∀ posted, (exposure l posted).toOption = some (some (scheduled l posted))) ∧
    (bankPosition (BookBank.file l true) l.contract.request (cut l)).toOption = some (BookBank.position l)) &&
  observedTest l (start l) (.suspended (bankRight l) (resume l)) &&
  observedTest l (resume l) (.payAfterHold (bankRight l)) &&
  decide ((damages l rates).toOption = some v ∧ v.performance = duty l true ∧
    v.penalty = 0 ∧ v.satisfied = 0 ∧
    v.grossLiability = max v.interest v.sameDelayLoss + v.otherLoss ∧
    v.additional = Money.paymentDuty l.contract.bank l.beneficiary
      (Transfer.mk (.money "RUB")) v.grossLiability)

theorem inspection_exact : inspection l candidate rates v = true ↔ inspected l candidate rates v := by
  simp only [inspection,inspected,separate,Bool.and_eq_true,dispatch_exact,observed_exact,
    bankPosition,decide_eq_true_iff,ok_option,and_assoc]

end Obligations.Audit.BookFill.Intake
