import Audit.BookFillTwelve
import Audit.PaymentSuretyConsistency
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)

open Security Surety

def postedBase :=
  let f := out.file
  let loan := postedInstallments f.loan f.journal
  (Penalty.loanDelay loan f.status f.calendar (fun _ => .liable)).breachOn (p.suretyPayment.day+1)

theorem posted_base :
    postedBase p out = dueBase (loanPosition (postedInstallments out.file.loan out.file.journal)
      out.file.status out.file.calendar p.suretyPayment.day).due := by
  have form (n : Nat) : (if n = 0 then none else some n) = dueBase n := by
    cases n <;> rfl
  refine Eq.trans ?_ (form _)
  unfold postedBase
  dsimp only
  cases out.file.status <;> rfl

theorem posted_identity (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b) :
    postedBase p out = dueBase (principal p - min p.suretyPayment.amount b) := by
  rw [posted_base,computed p out a b run before after]
  have changeDue := (PaymentSuretyConsistency.surety_principal_transfer (first p)
    p.suretyPayment.day p.suretyPayment.day (min p.suretyPayment.amount b)).2.1
  rw [if_pos (Nat.le_refl _)] at changeDue
  exact congrArg dueBase changeDue

def sameClaim :=
  let ref := (BookSanctions.account q).ref
  ref.contract = p.opening.loan.id ∧ ref.debtor = p.opening.loan.debtor ∧
  ref.creditor = p.opening.loan.creditor ∧ p.suretyPayment.day < q.interest.cut.day ∧
  nextBase p q = postedBase p out

theorem linked (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (cap : b ≤ principal p) (link : sameClaim p q out) : aligned p q b :=
  ⟨Nat.le_trans (Nat.min_le_right _ _) cap,link.2.2.2.2.trans (posted_identity p b a out run before after)⟩

end Obligations.Audit.BookFill
