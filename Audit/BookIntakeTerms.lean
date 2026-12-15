import Audit.BookIntakeRouteExact
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open Origin
variable (l : BookBank.Ledger Party) (price : BookDeposit.Ledger Party)
  (j : BookCash.Attempt String Party)

def priceCheck :=
  decide (price.contract = l.debt ∧ price.buyer = l.principal ∧ price.seller = l.beneficiary ∧
    (snapshot price).day ≤ l.day ∧
    BookDeposit.verify price [l.contract.id,l.contract.request] = some (BookDeposit.totals price) ∧
    (BookDeposit.totals price).balance = l.balance)

theorem price_exact : priceCheck l price = true ↔ linkedPrice l price := by rw [priceCheck,decide_eq_true_iff]; exact Iff.rfl

def attemptCheck :=
  decide (price.buyer ≠ price.seller ∧ price.buyer ≠ j.incoming ∧ price.seller ≠ j.incoming ∧
    0 < j.quantity ∧ ((attemptInput price j).book.check (snapshot price) (snapshot price)).toOption = some ())

theorem attempt_exact : attemptCheck price j = true ↔ AttemptOK price j := by
  rw [attemptCheck,decide_eq_true_iff,ok_option]
  constructor <;> rintro ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,c,d,e⟩

theorem resume_from_bank (b : BankSource Party) : ∃ ex pause, resumed b.ledger ex pause := by
  obtain ⟨ex,pause,h,_⟩ := b.checked.2.2.2.2.2.1
  exact ⟨ex,pause,h⟩

end Obligations.Audit.BookFill.Intake
