import Audit.BookOrderMixedInterAgainstPoolConservation
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
section
variable {A : Type} (t : Moment) (z : ReportData P A)

def carried (book : Ledger P) : Ledger P := {book with records := z.final.rows}

def balances (book : Ledger P) (k : Key P) :=
  ∃ x y, book.remaining k t t = .ok x ∧ (carried z book).remaining k t t = .ok y ∧
    y + sum k z = x

def equals (book : Ledger P) (k : Key P) :=
  match book.remaining k t t,(carried z book).remaining k t t with
  | .ok x,.ok y => decide (y + sum k z = x)
  | _,_ => false

theorem equals_exact (book : Ledger P) (k : Key P) :
    equals t z book k = true ↔ balances t z book k := by
  cases h : book.remaining k t t <;> cases g : (carried z book).remaining k t t <;>
    simp [equals,balances,h,g]

end
variable (t : Moment) (z : Report P) (a : Case P)

def reconciled :=
  t.before a.cut = false ∧ balances t z a.history.other a.history.notice.active.target ∧
  ∃ s g d, a.history.price.chain.atTime t = .ok s ∧ a.history.price.snapshot t = .ok (g,d) ∧
    sum a.history.notice.passive.target z ≤ s.account.holderBalance ∧
    (carried z (AssignedExecution.book a d)).remaining a.history.notice.passive.target t t =
      .ok (s.account.remaining - sum a.history.notice.passive.target z)

def closeOne :=
  !t.before a.cut && equals t z a.history.other a.history.notice.active.target &&
  match a.history.price.chain.atTime t,a.history.price.snapshot t with
  | .ok s,.ok (_,d) =>
    let k := a.history.notice.passive.target
    decide (sum k z ≤ s.account.holderBalance) &&
      ((carried z (AssignedExecution.book a d)).remaining k t t).toOption ==
        some (s.account.remaining - sum k z)
  | _,_ => false

theorem close_exact : closeOne t z a = true ↔ reconciled t z a := by
  simp only [closeOne,reconciled,Bool.and_eq_true,and_assoc,Bool.not_eq_true',equals_exact]
  cases a.history.price.chain.atTime t with
  | error => simp
  | ok s =>
    cases a.history.price.snapshot t with
    | error => simp
    | ok gd =>
      obtain ⟨g,d⟩ := gd
      simp only [Except.ok.injEq,Prod.mk.injEq,exists_eq_left',and_assoc,decide_eq_true_eq]
      have opt (x : Except (Damages.Issue String) Nat) (n : Nat) :
          (x.toOption == some n) = true ↔ x = .ok n := by
        cases x <;> simp [Except.toOption]
      simp [opt,and_assoc]

theorem outstanding (h : reconciled t z a) :
    ∃ s g d n, a.history.price.chain.atTime t = .ok s ∧ a.history.price.snapshot t = .ok (g,d) ∧
      (carried z (AssignedExecution.book a d)).remaining a.history.notice.passive.target t t = .ok n ∧
      n + sum a.history.notice.passive.target z + s.account.discharged =
        a.history.price.chain.base.claim.quantity ∧
      s.account.retained ≤ n := by
  obtain ⟨_,_,s,g,d,st,snap,bound,bal⟩ := h
  refine ⟨s,g,d,_,st,snap,bal,?_⟩
  have full := s.account.balanced
  have keep := s.account.withinRemaining
  unfold ClaimTransfer.Account.holderBalance at bound
  omega
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
