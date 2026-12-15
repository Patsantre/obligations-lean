import Audit.BookIntakeTitle
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

variable (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (hearing : Surety.Hearing Id Party)
  (cut : Moment) (day cash onDay : Nat) (d : Surety.Distribution)
  (m : Resale Id Party) (g : DealFacts Id Party)

variable (out : PostedPayments Id Party) (a b : Nat) (pool : Surety.Balances)

def review :=
  let ref := (BookSanctions.account q).ref
  decide (b ≤ a ∧ b ≤ principal p ∧
    ref.contract = p.opening.loan.id ∧ ref.debtor = p.opening.loan.debtor ∧
    ref.creditor = p.opening.loan.creditor ∧ p.suretyPayment.day < q.interest.cut.day ∧
    nextBase p q = postedBase p out ∧ (heard p hearing).toOption = some b ∧
    Security.totalBy (first p).returnedToSurety p.suretyPayment.day ≤ (first p).paid p.suretyPayment.day ∧
    out.file.terms.check.toOption = some () ∧ q.interest.cut.day < onDay ∧
    onDay ≤ cut.day ∧ cut.day ≤ day ∧ accounts out onDay = pool)

theorem review_exact : review p q hearing cut day onDay out a b pool = true ↔
    b ≤ a ∧ b ≤ principal p ∧ sameClaim p q out ∧ heard p hearing = .ok b ∧
    balancedBefore p ∧ out.file.terms.check = .ok () ∧ q.interest.cut.day < onDay ∧
    onDay ≤ cut.day ∧ cut.day ≤ day ∧ accounts out onDay = pool := by
  simp only [review,decide_eq_true_iff,ok_option,sameClaim,balancedBefore,and_assoc]

structure Result (Id Party : Type) where
  out : PostedPayments Id Party
  before : Nat
  after : Nat
  pool : Surety.Balances
  split : Surety.Distribution
  amount : Nat
  account : Collection Id Party split

def compute : Option (Result Id Party) :=
  p.post.toOption.bind fun posted =>
  (due p p.opening).toOption.bind fun old =>
  (due p (first p)).toOption.bind fun new =>
  let initial := accounts posted p.suretyPayment.day
  if review p q hearing cut day onDay posted old new initial then
    (initial.distribute cash (choose q.reading terms .priority)).toOption.bind fun alloc =>
    ((receive posted onDay alloc).file.collectiblePrincipal day p.demand none p.imputation).toOption.bind fun now =>
    if resale p cut onDay alloc m then
      (account p cut alloc m g).bind fun acct => some ⟨posted,old,new,initial,alloc,now,acct⟩
    else none
  else none

def valid (v : Result Id Party) :=
  p.post = .ok v.out ∧ due p p.opening = .ok v.before ∧ due p (first p) = .ok v.after ∧
  v.after ≤ v.before ∧ v.after ≤ principal p ∧ sameClaim p q v.out ∧
  heard p hearing = .ok v.after ∧ balancedBefore p ∧
  Realized p q terms v.out cut day v.amount v.pool cash onDay v.split ∧
  ResaleOK p v.split m onDay cut ∧ TitleOK p v.split m cut g v.account

end Obligations.Audit.BookFill.Intake
