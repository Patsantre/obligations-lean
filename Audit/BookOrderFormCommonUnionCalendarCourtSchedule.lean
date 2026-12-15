import Audit.BookOrderFormCommonUnionCalendarCourtAnswers
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause

open RecipientPayment Security

def lastDay : List AmountOnDay → Nat
  | [] => 0
  | x :: xs => max x.day (lastDay xs)

theorem totals_stop (xs : List AmountOnDay) (n : Nat) (h : lastDay xs ≤ n) :
    totalBy xs (n+1) = totalBy xs n := by
  unfold totalBy
  generalize 0 = acc
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [lastDay,Nat.max_le] at h
    simp only [List.foldl_cons,if_pos h.1,if_pos (show x.day ≤ n+1 from Nat.le.step h.1)]
    exact ih h.2 _

def scheduleCycle (a : Installments String P) (liability : Nat → Penalty.Liability) :
    Cycle (Penalty.installmentDelay a liability).breachOn := by
  let bound := max a.openedOn (max (lastDay a.payments) (lastDay a.schedule))
  refine ⟨bound+1,1,by decide,?_⟩
  rintro (_|n) h
  · omega
  have past := Nat.le_of_succ_le_succ h
  simp only [bound,Nat.max_le] at past
  have due : (a.position (n+1)).due = (a.position n).due := by
    simp only [Installments.position,Installments.positionAfterReturns,
      if_neg (Nat.not_lt.mpr past.1),if_neg (Nat.not_lt.mpr (Nat.le.step past.1)),
      totals_stop _ n past.2.1,totals_stop _ n past.2.2]
  change (if (a.position (n+1)).due = 0 then none else some (a.position (n+1)).due) =
    (if (a.position n).due = 0 then none else some (a.position n).due)
  rw [due]

open BookPayments

def fromPayments (c : BookPayments.Contract) (h : Horizon) (start : Moment)
    (b : PaymentAllocation.Amounts) (rs : List BookPayments.Record)
    (key : PaymentAllocation.Side → Discharge.Target String P) (episode : String)
    (d : BookPayments.Interest String P) (r : Profile) (t : BookSanctions.Terms String P)
    (rates : RateData d.rates) (liable : Cycle d.liability) : Certified P :=
  let sched := CalendarPaymentInterest.principalSchedule (calendarCase c b) d.side (key d.side).duty
    (key d.side).debtor (key d.side).creditor start.day (BookPayments.finish (BookPayments.initial b) rs)
  ⟨BookSanctions.context c h start b rs key episode d r t,
    ⟨⟨scheduleCycle sched d.liability,liable⟩,rates,(),()⟩⟩

end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
