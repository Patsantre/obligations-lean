import Audit.BatchWireDossier
import Audit.CalendarPaymentFamily

namespace Obligations.Audit.BatchCalendar
open Consistency Composition PaymentAllocation PerformanceTerm TimingOfSale
open BatchTimeline BatchPayments BatchSettlement
open DatedPaymentConsistency (Period)
open Surety (Moment)

structure Terms where
  period : Period
  arose : Nat
  formed : arose ≤ period.date + 1
  policy : EarlyPolicy

structure CalendarBook (P : Type) where
  calendar : Calendar
  terms : Debt P → Terms

variable {P : Type} [DecidableEq P]
variable (cal : CalendarBook P) (k : Debt P) (e : Event P)

def window : Window :=
  let p := (cal.terms k).period
  (Allowance.calendarDays p.count p.positive).window cal.calendar p.date

theorem window_exact (w : Window) :
    cal.calendar.validDaysAfterDate (cal.terms k).period.date (cal.terms k).period.count w ↔
      w = window cal k := by
  have valid : cal.calendar.validDaysAfterDate (cal.terms k).period.date (cal.terms k).period.count
      (window cal k) := ⟨rfl,cal.calendar.firstOpenAtOrAfter _⟩
  exact ⟨fun h => daysAfterDate_compatible _ _ _ _ _ h valid,fun h => h.symm ▸ valid⟩

def scheduled (b : Ledger P) :=
  ∃ d, b.findDuty k = .ok d ∧ d.case.schedule.opens = ⟨(cal.terms k).arose,0⟩ ∧
    d.case.schedule.due = [⟨⟨(window cal k).last+1,0⟩,d.case.schedule.units⟩]

def timed :=
  let p := e.payment
  p.facts.timing = .dated (window cal p.first).last (window cal p.second).last ∧
  p.facts.expired .first = false ∧ p.facts.expired .second = false

def assessment (x y : Nat) : Assessment DatedPaymentConsistency.Case Unit :=
  let p := e.payment
  ⟨⟨cal.calendar,(cal.terms p.first).period,(cal.terms p.second).period,
    p.facts.firstSecurity,p.facts.secondSecurity,p.facts.direction,⟨x,y⟩,p.cash⟩,
    e.stamp,e.stamp,()⟩

theorem order (x y : Nat) (ok : timed cal e) :
    e.payment.facts.order e.stamp.day =
      .ok (CalendarPaymentFamily.receipt e.stamp.day (assessment cal e x y)).history.order := by
  obtain ⟨dates,one,two⟩ := ok
  change _ = .ok (datedOrder (window cal e.payment.first).last (window cal e.payment.second).last
    e.payment.facts.firstSecurity e.payment.facts.secondSecurity e.stamp.day e.payment.facts.direction)
  cases d : e.payment.facts.direction <;>
    simp [PaymentDirectionConsistency.Facts.order,dates,PairTiming.creditOrder,d,one,two,datedOrder,pure,Except.pure,bind,Except.bind]

theorem calendar (ns : Notices P) (b : Ledger P) (r : Answer) (ok : timed cal e)
    (step : accepted ns b e r) :
    ∃ l x y, Setoff.evaluate b ns e.stamp = .ok l ∧
      opening e.stamp e.stamp l e.payment.first = some x ∧
      opening e.stamp e.stamp l e.payment.second = some y ∧
      Witness (CalendarPaymentFamily.family e.stamp.day) (assessment cal e x y) r ∧
      CalendarPaymentFamily.post (assessment cal e x y) = .ok r := by
  obtain ⟨l,_,run,⟨x,y,q,first,second,read,w⟩,_⟩ := step
  cases Except.ok.inj (read.symm.trans (order cal e x y ok))
  have h := (CalendarPaymentFamily.outcome_exact (assessment cal e x y) r).mpr w
  exact ⟨l,x,y,run,first,second,h,(CalendarPaymentFamily.post_exact _
    (by simp [assessment,Moment.before]) r).mpr h⟩

def offer (day : Nat) : Assessment EarlyPerformanceConsistency.History Unit :=
  ⟨⟨window cal k,(cal.terms k).policy,(cal.terms k).arose,(cal.terms k).formed,
    day,true,false⟩,⟨day,24⟩,⟨day,24⟩,()⟩

def timing (day : Nat) := classify (window cal k) (cal.terms k).policy day

theorem full (day : Nat) (arose : (cal.terms k).arose ≤ day) :
    Witness EarlyPerformanceConsistency.early (offer cal k day) ⟨timing cal k day,false,false⟩ := by
  obtain ⟨o,w⟩ := EarlyPerformanceConsistency.early_realizable (offer cal k day)
    ⟨by simp [offer,Moment.before],arose,Nat.le_refl _⟩
  have date : timing cal k day = o.timing := w.2 () .timing (.timing _) rfl
  have paid : false = o.stillDue := by
    have d := w.2 () .repeatedDemand (.answer _) rfl
    simpa [offer,EarlyPerformanceConsistency.early] using d
  have review : false = o.reviewRefusal := w.2 () .reviewRefusal (.answer _) rfl
  have same : o.stillDue = o.reviewRefusal := paid.symm.trans review
  rw [date,paid]
  cases o
  cases same
  exact w

theorem registered : Paragraphs.Specializes EarlyPerformanceConsistency.early
    (Paragraphs.entry ⟨.performance,8⟩).statement := .direct

end Obligations.Audit.BatchCalendar
