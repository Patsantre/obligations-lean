import Audit.BookPaymentDaily

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)
open CalendarPaymentInterest CalendarPaymentSanctions
variable (c : Contract) (h : Horizon) (start : Moment) (b : Amounts)
  (xs : List Transfer) (rs : List Record) (ok : compile c h start b xs = .ok rs)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
  (key : Side → Discharge.Target K P) (episode : K) (different : distinct key)
variable (s : Side) (currency district : K) (rates : Damages.DefaultInterest.Rates K)
  (liability : Nat → Penalty.Liability)

def debt : Debt K P :=
  ⟨s,(key s).contract,(key s).duty,episode,currency,district,(key s).debtor,
    (key s).creditor,start.day,h.cut,rates,liability⟩

def account := (debt h start key episode s currency district rates liability).account
  (calendarCase c b) (finish (initial b) rs)

variable (r : Profile) (o : Ledger rs) (locals)
    (w : Witness (review rs r) (assess (date h) r) (o,locals))

theorem base (day : Nat) :
    (account c h start b rs key episode s currency district rates liability).incident.breachOn (day+1) =
      baseAt c start b rs o s day := by
  let cal := calendarCase c b
  let sched := principalSchedule cal s (key s).duty (key s).debtor (key s).creditor
    start.day (finish (initial b) rs)
  have pay : Security.totalBy sched.payments day = paidBy rs o s day :=
    dated_sum h rs b (in_scope _ _ _ _ _ _ ok).1 r o locals w s day
  have bal : amount cal.balances s = component b s := by cases s <;> rfl
  have plan : Security.totalBy sched.schedule day =
      if dueDay cal s ≤ day then component b s else 0 := by
    change Security.totalBy [⟨dueDay cal s,amount cal.balances s⟩] day = _
    simp [Security.totalBy,bal]
  change (if (sched.position day).due = 0 then none else some (sched.position day).due) = _
  have amountDue : (sched.position day).due =
      if start.day ≤ day ∧ dueDay cal s ≤ day then component b s - paidBy rs o s day else 0 := by
    change min (if day < start.day then 0 else amount cal.balances s -
      (Security.totalBy sched.payments day - 0))
      (Security.totalBy sched.schedule day - (Security.totalBy sched.payments day - 0)) = _
    rw [pay,plan,bal]
    split <;> split <;> split <;> omega
  rw [amountDue]
  unfold baseAt
  dsimp only [cal]
  split <;> split <;> split <;> first | rfl | omega | contradiction

theorem computed (day : Nat) :
    dailyBase (calendarCase c b) s start.day (visible h xs) (day+1) =
      .ok (baseAt c start b rs o s day) := by
  rw [← base c h start b xs rs ok key episode s currency district rates liability r o locals w day]
  exact dailyBase_exact _ _ _ _ _ _ _ _ _ _ _ _ _
    (same_book _ _ _ _ _ _ key episode different ok) (chronological_run _ _ _ _ _ _ ok) _

end Obligations.Audit.BookPayments
