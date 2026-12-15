import Audit.BookLivingSchedule
namespace Obligations.Audit.BookLiving
open MaintenanceIndexation
open CurrencyClause (Nominal Rounding)

open MaintenancePayments MaintenanceConsistency PaymentAllocation

structure Pair (P : Type) where
  payer : P
  recipient : P
  purpose : Purpose
  direct : purpose ≠ .otherPayment
  base : Nat
  old : Positive
  first : Positive
  second : Positive
  firstDay : Nat
  secondDay : Nat
  ordered : firstDay < secondDay
  costs : Side → Nat
  terms : Side → Option Nat

variable {P B L : Type} [DecidableEq B] (a : Pair P)

def Pair.makeAward : Except MaintenanceIndexation.Issue (Award P) := do
  let m := standard a.old a.first 0
  let guarantee ← installmentAmount a.purpose a.base m none .exact
  return ⟨a.payer,a.recipient,a.purpose,a.base,
    ⟨a.firstDay,m,a.terms .first,a.costs .first,.exact⟩,
    ⟨a.secondDay,standard a.old a.second guarantee,a.terms .second,a.costs .second,.exact⟩,a.ordered⟩

theorem carries (w : Award P) (ok : a.makeAward = .ok w) :
    ∃ g, max (a.base*a.first.val) (a.base*a.old.val) = g*a.old.val ∧
      w.second.method = standard a.old a.second g ∧
      ∀ n, installmentAmount w.purpose w.initialAmount w.second.method
        w.second.amountByTerms w.second.rounding = .ok n ↔
        max (max (a.base*a.second.val) (max a.base g*a.old.val))
          ((a.terms .second).getD 0*a.old.val) = n*a.old.val := by
  cases h : installmentAmount a.purpose a.base (standard a.old a.first 0) none .exact with
  | error e => simp [Pair.makeAward,h,bind,Except.bind] at ok
  | ok g =>
    simp [Pair.makeAward,h,bind,Except.bind,pure,Except.pure] at ok
    subst w
    refine ⟨g,?_,rfl,fun n => indexed _ a.direct _ _ _ _ _ _⟩
    simpa using (indexed _ a.direct _ _ _ _ _ _).mp h

theorem claim (w : Award P) (ok : a.makeAward = .ok w)
    (ts : List (Transfer B L)) (day : Nat) (mature : w.second.dueDay ≤ day)
    (l : Ledger) (posted : w.ledgerThrough ts day = .ok l)
    (n : Nat) (amount : installmentAmount w.purpose w.initialAmount w.second.method
      w.second.amountByTerms w.second.rounding = .ok n) :
    (∃ g, max (a.base*a.first.val) (a.base*a.old.val) = g*a.old.val ∧ g ≤ n) ∧
    bookedTotal l = ts.foldr (fun t z => visibleAmount t day + z) 0 ∧
    w.claimAsOf ts .second day = .ok (Money.paymentDuty w.payer w.recipient id
      (n - (l.credited.second - w.second.collectionCosts))) := by
  obtain ⟨g,first,_,formula⟩ := carries a w ok
  have eq := (formula n).mp amount
  have low : max a.base g * a.old.val ≤ n*a.old.val := by omega
  rw [Nat.mul_comm,Nat.mul_comm n] at low
  have bound := Nat.le_of_mul_le_mul_left low a.old.property
  refine ⟨⟨g,first,by omega⟩,ledger_conserves ⟨w,ts⟩ day l posted,?_⟩
  have h := principal_matches w l .second day
  simp [principal,Award.period,Nat.not_lt_of_ge mature,amount,Except.mapError,Except.map] at h
  cases r : w.remaining l .second day <;> simp [r,Except.map] at h
  simp [Award.claimAsOf,posted,r,h,bind,Except.bind,pure,Except.pure]

end Obligations.Audit.BookLiving
