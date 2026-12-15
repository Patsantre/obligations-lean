import Audit.BookIntakePayments
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

variable (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (hearing : Surety.Hearing Id Party)
  (cut : Moment) (day cash onDay : Nat) (d : Surety.Distribution)
  (m : Resale Id Party) (g : DealFacts Id Party)

private theorem guard_ok {A : Type} (b : Bool) (x : Option A) (v : A) :
    (if b then x else none) = some v ↔ b = true ∧ x = some v := by
  cases b <;> simp

theorem compute_exact (v : Result Id Party) :
    compute p q terms hearing cut day cash onDay m g = some v ↔
      valid p q terms hearing cut day cash onDay m g v := by
  simp only [compute,Option.bind_eq_some,ok_option,guard_ok,review_exact,resale_exact,
    account_exact,Option.some.injEq]
  constructor
  · rintro ⟨out,run,a,before,b,after,⟨ord,cap,link,bond,initial,check,clock,entry,last,atSale⟩,
      dist,split,amount,now,deal,acct,title,rfl⟩
    exact ⟨run,before,after,ord,cap,link,bond,initial,
      ⟨check,clock,entry,last,rfl,atSale,split,now⟩,deal,title⟩
  rcases v with ⟨out,a,b,pool,dist,amount,acct⟩
  rintro ⟨run,before,after,ord,cap,link,bond,initial,sale,deal,title⟩
  change Realized p q terms out cut day amount pool cash onDay dist at sale
  have e := sale.start
  subst pool
  exact ⟨out,run,a,before,b,after,
    ⟨ord,cap,link,bond,initial,sale.valid,sale.afterInterest,sale.booked,sale.ended,sale.atReceipt⟩,
    dist,sale.split,amount,sale.dueNow,deal,acct,title,rfl⟩

theorem failed :
    compute p q terms hearing cut day cash onDay m g = none ↔
      ¬∃ v, valid p q terms hearing cut day cash onDay m g v := by
  simp only [← compute_exact]
  cases compute p q terms hearing cut day cash onDay m g <;> simp

end Obligations.Audit.BookFill.Intake
