import Audit.BookOrderFormSearch
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def consistent :=
  z.q.reading = sarbash ∧ z.cash = proceeds z o s ∧ z.onDay = s.first.sold.day ∧
  Events.available (debtOf z.p) z.cut z.day (rowAt z.p z.day z.transfer o s) = true ∧
  Checked z.p rows z.cut z.day z.q.interest.cut.day s ∧
  ∃ v, Intake.verified z v ∧ Intake.within z = true

theorem agreement : read z rows o = some s ↔ consistent z rows o s := by
  rw [read_exact]
  simp only [localTest,Bool.and_eq_true,decide_eq_true_eq,Intake.other_exact,
    Intake.review_exact,Intake.resale_exact,Option.isSome_iff_exists,Intake.account_exact]
  constructor
  · rintro ⟨n,a,b,computed,before,after,⟨⟨⟨⟨⟨⟨profile,cash,day⟩,av⟩,other⟩,bound⟩,review⟩,deal⟩,acct,title⟩
    obtain ⟨ord,cap,link,bond,prior,_⟩ := review
    have facts := (calculate_exact ..).mp ((Timed.compute_exact ..).mp computed).1
    have sale := initial_realized _ _ _ _ _ _ _ _ z.q z.terms profile computed
    refine ⟨profile,cash,day,av,facts,⟨s.base,a,b,Summary.pool z.p s,
      initial z.p z.transfer o s,n,acct⟩,⟨?_,other⟩,bound⟩
    refine ⟨facts.post,before,after,ord,cap,link,bond,prior,?_,?_,title⟩
    · rw [cash,day]; exact sale
    rw [day]; exact deal
  rintro ⟨profile,cash,day,av,facts,⟨out,a,b,pool,dist,n,acct⟩,
    ⟨⟨post,before,after,ord,cap,link,bond,prior,sale,deal,title⟩,other⟩,bound⟩
  dsimp only at post before after ord cap link bond sale deal title
  have eq := Except.ok.inj (post.symm.trans facts.post)
  subst out
  rw [cash,day] at sale
  rw [day] at deal
  have base := sale.start
  subst pool
  have split := sale.split
  rw [profile] at split
  have e : dist = initial z.p z.transfer o s := Except.ok.inj (split.symm.trans (conserved _ _ _).1)
  subst dist
  exact ⟨n,a,b,(Timed.compute_exact ..).mpr ⟨(calculate_exact ..).mpr facts,sale.dueNow⟩,
    before,after,⟨⟨⟨⟨⟨⟨profile,cash,day⟩,av⟩,other⟩,bound⟩,
    ⟨ord,cap,link,bond,prior,sale.valid,sale.afterInterest,sale.booked,sale.ended,sale.atReceipt⟩⟩,
    deal⟩,acct,title⟩

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
