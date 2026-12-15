import Audit.BookFillReceipt
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

open Security
open Surety (Distribution Balances RecoveryFile)
variable (out : PostedPayments Id Party) (onDay t : Nat) (d : Distribution)

def accounts : Balances := ⟨(position out t).balance,out.file.unreimbursed t⟩

theorem accounts_exact (valid : out.file.terms.check = .ok ())
    (sel : out.file.terms.selects out.file.loan.id out.file.loan.debtor out.file.loan.creditor = true) :
    out.file.balances t = .ok (accounts out t) := by
  unfold RecoveryFile.balances
  have check : (do
      out.file.terms.check |>.mapError Surety.RecoveryIssue.suretyTerms
      if !out.file.terms.selects out.file.loan.id out.file.loan.debtor out.file.loan.creditor then
        throw Surety.RecoveryIssue.differentDebt : Except Surety.RecoveryIssue Unit) = .ok () := by
    simp [valid,sel,Except.mapError,bind,Except.bind]
    rfl
  change Except.bind (do
      out.file.terms.check |>.mapError Surety.RecoveryIssue.suretyTerms
      if !out.file.terms.selects out.file.loan.id out.file.loan.debtor out.file.loan.creditor then
        throw Surety.RecoveryIssue.differentDebt : Except Surety.RecoveryIssue Unit) _ = _
  rw [check]
  simp [Except.bind,Surety.Debt.covered,bind,pure,Except.pure,Except.mapError]
  rfl

theorem accounts_move :
    accounts (receive out onDay d) t =
      ⟨(accounts out t).originalCreditor - (if onDay ≤ t then d.toCreditor else 0),
       (accounts out t).surety - (if onDay ≤ t then d.toSurety else 0)⟩ := by
  unfold accounts
  rw [(credit_position out onDay t d).1,credit_returns]

end Obligations.Audit.BookFill
