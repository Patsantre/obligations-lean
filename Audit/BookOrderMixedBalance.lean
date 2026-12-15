import Audit.BookOrderMixedUnique
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace Chain
open PaymentAllocation
structure State where
  debts : Amounts
  counter : Nat
  used : Nat := 0
  unused : Nat := 0
  deriving DecidableEq

def step (s : State) : Entry → Except Unresolved State
  | .pay x o => do
    let d ← o.credit s.debts x.proceeds
    return ⟨⟨s.debts.first - d.shares.first,s.debts.second - d.shares.second⟩,
      s.counter,s.used,s.unused + d.unapplied⟩
  | .offset _ _ cap =>
    let n := min s.debts.first (min s.counter cap)
    .ok ⟨⟨s.debts.first - n,s.debts.second⟩,s.counter - n,s.used + n,s.unused⟩

def book (s : State) : List Entry → Except Unresolved State
  | [] => .ok s
  | x :: xs => (step s x).bind fun mid => book mid xs

def cashIn : Entry → Nat
  | .pay x _ => x.proceeds
  | _ => 0
def bound : Entry → Nat
  | .offset _ _ cap => cap
  | _ => 0
def sum (f : Entry → Nat) : List Entry → Nat
  | [] => 0
  | x :: xs => f x + sum f xs

structure Conserved (s t : State) (cash cap : Nat) : Prop where
  first : t.debts.first ≤ s.debts.first
  second : t.debts.second ≤ s.debts.second
  posted : s.unused ≤ t.unused ∧ t.unused ≤ s.unused + cash
  limited : s.used ≤ t.used ∧ t.used ≤ s.used + cap
  counter : s.counter + s.used = t.counter + t.used
  balance : s.debts.total + t.unused + s.used = t.debts.total + s.unused + t.used + cash

theorem once_conserved (s t : State) (x : Entry) (ok : step s x = .ok t) :
    Conserved s t (cashIn x) (bound x) := by
  cases x with
  | offset a b cap =>
    simp only [step,Except.ok.injEq] at ok
    subst t
    constructor <;> simp only [Amounts.total,cashIn,bound] <;> omega
  | pay lot order =>
    cases h : order.credit s.debts lot.proceeds with
    | error err => simp [step,h,bind,Except.bind] at ok
    | ok d =>
      simp only [step,h,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
      subst t
      have a := d.accountedFor
      have b := d.withinFirst
      have c := d.withinSecond
      unfold Amounts.total at a
      constructor <;> simp only [Amounts.total,cashIn,bound] <;> omega

theorem conserved (s t : State) (xs : List Entry) (ok : book s xs = .ok t) :
    Conserved s t (sum cashIn xs) (sum bound xs) := by
  induction xs generalizing s with
  | nil =>
    simp only [book,Except.ok.injEq] at ok
    subst t
    constructor <;> simp [sum]
  | cons x xs ih =>
    cases e : step s x with
    | error err => simp [book,e,Except.bind] at ok
    | ok m =>
      simp only [book,e,Except.bind] at ok
      obtain ⟨_,_,_,_,_,_⟩ := once_conserved _ _ _ e
      obtain ⟨_,_,_,_,_,_⟩ := ih m ok
      simp only [sum]
      constructor <;> omega
end Chain

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
