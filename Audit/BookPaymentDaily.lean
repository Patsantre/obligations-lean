import Audit.BookPaymentCalendar

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)
open CalendarPaymentInterest CalendarPaymentSanctions

def entries (a : State) (s : Side) :=
  (a.rows s).map fun e => (⟨e.when.day,e.amount⟩ : RecipientPayment.AmountOnDay)

def byDay (r : Record) (s : Side) (day : Nat) :=
  if r.file.cut.day ≤ day then component r.payment.shares s else 0

theorem cumulative (rs : List Record) (a : State) (s : Side) (day : Nat) :
    Security.totalBy (entries (finish a rs) s) day =
      count rs (fun r => byDay r s day) + Security.totalBy (entries a s) day := by
  induction rs generalizing a with
  | nil => exact (Nat.zero_add _).symm
  | cons r rs ih =>
    let step := fun (n : Nat) (e : RecipientPayment.AmountOnDay) =>
      if e.day ≤ day then n + e.amount else n
    have add (xs : List RecipientPayment.AmountOnDay) (n m : Nat) :
        xs.foldl step (n+m) = n + xs.foldl step m := by
      induction xs generalizing m with
      | nil => rfl
      | cons x xs prev =>
        by_cases le : x.day ≤ day <;> simp [step,le,Nat.add_assoc] <;> apply prev
    have extra : Security.totalBy (entries (advance a r) s) day =
        byDay r s day + Security.totalBy (entries a s) day := by
      change (entries a s).foldl step (step 0 ⟨r.file.cut.day,component r.payment.shares s⟩) = _
      by_cases le : r.file.cut.day ≤ day <;>
        simp [step,byDay,le,Security.totalBy] <;> simpa using add (entries a s) (component r.payment.shares s) 0
    rw [cons]
    change Security.totalBy (entries (finish (advance a r) rs) s) day = _
    rw [ih,extra]
    omega

def paidBy (rs : List Record) (o : Ledger rs) (s : Side) (day : Nat) :=
  total rs fun j => if (rows rs j).file.cut.day ≤ day then o (j,.credited s) else (0 : Nat)

theorem dated_sum (h : Horizon) (rs : List Record) (b : Amounts)
    (ok : ready (rows rs)) (r : Profile) (o : Ledger rs) (locals)
    (w : Witness (review rs r) (assess (date h) r) (o,locals)) (s : Side) (day : Nat) :
    Security.totalBy (entries (finish (initial b) rs) s) day = paidBy rs o s day := by
  obtain ⟨vs,_,rfl⟩ := (BookPayments.exact (rows rs) ok (assess (date h) r)
    (domain (scope (rows rs)) r) o).mp ⟨locals,w⟩
  rw [cumulative]
  rfl

def baseAt (c : Contract) (start : Moment) (b : Amounts) (rs : List Record)
    (o : Ledger rs) (s : Side) (day : Nat) :=
  let balance := component b s - paidBy rs o s day
  if start.day ≤ day ∧ dueDay (calendarCase c b) s ≤ day ∧ balance ≠ 0 then some balance else none

end Obligations.Audit.BookPayments
