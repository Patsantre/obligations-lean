import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaOutcome
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaClassify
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
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
abbrev Key (P : Type) := String × Kind × P × P

def obligationKey (d : Due P) : Key P := (d.source,d.kind,d.debtor,d.creditor)
def paymentKey (x : Funds.Transfer P) : Key P := (x.source,x.kind,x.sender,x.recipient)
def claimsFor (k : Key P) (ds : List (Due P)) :=
  BatchPayments.sum (fun d => if obligationKey d = k then d.units else 0) ds
def paidFor (k : Key P) (xs : List (Funds.Transfer P)) :=
  BatchPayments.sum (fun x => if paymentKey x = k then x.units else 0) xs

theorem plus (k : Key P) (ds es : List (Due P)) :
    claimsFor k (ds ++ es) = claimsFor k ds + claimsFor k es := by
  unfold claimsFor
  induction ds with
  | nil => simp [BatchPayments.sum]
  | cons d ds ih => simp [BatchPayments.sum,ih,Nat.add_assoc]

theorem perClaim (x : Funds.Transfer P) (ds ys : List (Due P)) (h : deduct x ds = some ys)
    (k : Key P) :
    claimsFor k ys + (if paymentKey x = k then x.units else 0) = claimsFor k ds := by
  induction ds generalizing ys with
  | nil => contradiction
  | cons d ds ih =>
    rw [deduct] at h
    split at h
    · rename_i ok
      have eq : paymentKey x = obligationKey d := by
        simpa [paymentKey,obligationKey,matchesDue] using ok
      split at h
      · rename_i cap
        cases Option.some.inj h
        simp only [claimsFor,BatchPayments.sum,eq,obligationKey]
        split <;> omega
      contradiction
    cases e : deduct x ds with
    | none => simp [e] at h
    | some z =>
      simp [e] at h
      subst ys
      have g := ih z e
      simp only [claimsFor,BatchPayments.sum] at g ⊢
      omega

structure State (P : Type) where
  book : Round.Journal P
  debts : List (Due P) := []
  sent : List (Funds.Transfer P) := []
  retained : Nat := 0

def ledger (w : State P) : Funds.Ledger P :=
  let r := w.book.page.record
  ⟨r.sheet,w.debts,r.through,r.seen,volume w.sent,newCash w.sent⟩

def tracked (w : State P) (a : Allocation P) :=
  w.retained = a.retained ∧ due w.debts + volume w.sent = due a.claims ∧
  ∀ k, claimsFor k w.debts + paidFor k w.sent = claimsFor k a.claims

def principal (w : State P) := gross w.book + newCash w.sent

def safe (b : Base P) (v : Evidence) (rows : Rows P) (w : State P) :=
  Round.safe b rows w.book ∧
  ∃ a, allocate b.origin.history.price.chain.base.claim.debtor v w.book.receipts = some a ∧ tracked w a
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
