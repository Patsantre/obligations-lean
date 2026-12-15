import Audit.BookIntake
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

variable (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (hearing : Surety.Hearing Id Party)
  (cut : Moment) (day cash onDay : Nat) (d : Surety.Distribution)
  (m : Resale Id Party) (g : DealFacts Id Party)

def resale :=
  decide (p.suretyPayment.amount ≠ 0 ∧ m.paymentId ≠ m.deal ∧ 0 < d.remaining.surety ∧
    0 < m.quantity ∧ m.buyer ≠ p.opening.terms.surety ∧ m.buyer ≠ p.opening.loan.debtor ∧
    p.opening.terms.surety ≠ p.opening.loan.debtor ∧
    (Moment.mk onDay 0).before m.effective = true ∧ m.delivered.before m.effective = false ∧
    m.delivered.before cut = true ∧ cut.before m.arisen = false) &&
  m.possible.all (fun t => decide (t.before m.effective = false ∧ m.delivered.before t = false))

theorem resale_exact : resale p cut onDay d m = true ↔ ResaleOK p d m onDay cut := by
  simp only [resale,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,and_assoc]
  constructor <;> rintro ⟨a,b,c,e,f,h,i,j,k,l,n,o⟩ <;> exact ⟨a,b,c,e,f,h,i,j,k,l,n,o⟩

def title :=
  decide (g.form.source = p.opening.loan.id ∧ m.effective.before g.form.agreed = false ∧
    cut.before m.effective = false ∧ (whenPaid p).before m.effective = true ∧
    m.effective.before g.received = true ∧ g.received.before m.delivered = true ∧
    0 < g.payment ∧ g.rival ≠ m.deal ∧ m.effective.before g.third.acquired = true ∧
    g.paidOn.before g.third.acquired = false ∧ g.received.before g.paidOn = true ∧
    0 < g.toRival) &&
  m.possible.all (fun t => g.received.before t) &&
  registration (registryAt p d m cut g).history (registryAt p d m cut g).knownThrough &&
  risk (riskAt p d m cut g)

def account : Option (Collection Id Party d) :=
  if title p cut d m g then ((titleFile p d m cut g).atTime g.received).toOption else none

theorem ok_option {E A : Type} (x : Except E A) (v : A) :
    x.toOption = some v ↔ x = .ok v := by
  cases x <;> simp [Except.toOption]

theorem account_exact (acct : Collection Id Party d) :
    account p cut d m g = some acct ↔ TitleOK p d m cut g acct := by
  have rule : account p cut d m g = some acct ↔ title p cut d m g = true ∧
      (titleFile p d m cut g).atTime g.received = .ok acct := by
    unfold account
    cases title p cut d m g <;> simp [ok_option]
  rw [rule]
  simp only [title,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,and_assoc,
    registration_exact,risk_exact]
  constructor
  · rintro ⟨a,b,c,e,f,h,i,j,k,l,n,o,v,w,x,y⟩
    exact ⟨a,b,c,e,f,h,v,i,j,k,l,n,o,w,y,x⟩
  rintro ⟨a,b,c,e,f,h,v,i,j,k,l,n,o,w,y,x⟩
  exact ⟨a,b,c,e,f,h,i,j,k,l,n,o,v,w,x,y⟩

end Obligations.Audit.BookFill.Intake
