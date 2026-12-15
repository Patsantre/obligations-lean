import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleBook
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
namespace Title
def accrue (w z : Flow.State P) (r : Rights P) : Rights P :=
  fun k => (original k,claimsFor k z.debts - claimsFor k w.debts) :: r k

variable (b : Base P) (v : Evidence) (letters : List (Letter P))

theorem unchangedDebts (w z : Flow.State P) (x : Round.Event P)
    (h : Flow.step b v letters w (.ordinary x) = some z) :
    (∀ y, x ≠ .wire y) → z.debts = w.debts := by
  intro g
  cases t : Round.step b letters w.book x with
  | none => simp [Flow.step,t] at h
  | some j =>
    simp only [Flow.step,t,Option.bind] at h
    cases x with
    | wire y => exact False.elim (g y rfl)
    | transfer | offset => cases Option.some.inj h; rfl

theorem ordinary_added (w z : Flow.State P) (x : Round.Event P)
    (h : Flow.step b v letters w (.ordinary x) = some z) (k : Key P) :
    claimsFor k w.debts ≤ claimsFor k z.debts := by
  cases t : Round.step b letters w.book x with
  | none => simp [Flow.step,t] at h
  | some j =>
    simp only [Flow.step,t,Option.bind] at h
    cases x with
    | transfer | offset => cases Option.some.inj h; exact Nat.le_refl _
    | wire y =>
      cases q : j.receipts.head? with
      | none => simp [Flow.append,q] at h
      | some a =>
        cases g : resolve b.origin.history.price.chain.base.claim.debtor v a with
        | none => simp [Flow.append,q,g] at h
        | some d =>
          simp [Flow.append,q,g] at h
          subst z
          simp [add,plus]; omega

theorem accrued (w z : Flow.State P) (r : Rights P) (x : Round.Event P)
    (s : valid w r) (h : Flow.step b v letters w (.ordinary x) = some z) :
    valid z (accrue w z r) := by
  intro k
  change (claimsFor k z.debts - claimsFor k w.debts) + total (r k) = _
  rw [s k,Nat.sub_add_cancel (ordinary_added b v letters w z x h k)]

theorem separate (w z : Flow.State P) (r : Rights P) (x : Round.Event P)
    (h : Flow.step b v letters w (.ordinary x) = some z) (other : ∀ y, x ≠ .wire y)
    (k : Key P) (p : P) : balance p (accrue w z r k) = balance p (r k) := by
  have eq := unchangedDebts b v letters w z x h other
  simp [accrue,eq,balance,BatchPayments.sum]
end Title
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
