import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleSafe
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
variable (b : Base P) (v : Evidence) (letters : List (Letter P))

theorem append_run (w : Register P) (xs ys : List (Entry P)) :
    run b v letters w (xs ++ ys) =
      (run b v letters w xs).bind fun y => run b v letters y ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases t : step b v letters w x <;> simp [run,t,ih]

theorem closed (w z : Register P) (xs : List (Entry P)) (s : matched w)
    (h : run b v letters w xs = some z) : matched z := by
  induction xs generalizing w with
  | nil => cases Option.some.inj h; exact s
  | cons x xs ih =>
    cases t : step b v letters w x with
    | none => simp [run,t] at h
    | some y =>
      simp only [run,t,Option.bind] at h
      exact ih y (step_safe _ _ _ _ _ _ s t) h

def reconciles (w : Register P) :=
  matched w ∧
  gross w.core.book + newCash w.actual = principal w.core ∧
  due w.core.debts + volume w.actual + w.core.retained =
    BatchPayments.sum Receipt.tender w.core.book.receipts ∧
  ∃ a, allocate b.origin.history.price.chain.base.claim.debtor v w.core.book.receipts = some a ∧
    ∀ k, total (w.rights k) + paidFor k w.core.sent = claimsFor k a.claims

theorem prefix_safe {rows : Rows P} (w z : Register P) (xs ys : List (Entry P))
    (ok : safe b v rows w.core) (s : matched w)
    (h : run b v letters w (xs ++ ys) = some z) :
    ∃ y, run b v letters w xs = some y ∧ run b v letters y ys = some z ∧
      safe b v rows y.core ∧ principal y.core = principal w.core ∧ reconciles b v y ∧
      ∀ u, run b v letters w xs = some u → u = y := by
  rw [append_run] at h
  cases t : run b v letters w xs with
  | none => simp [t] at h
  | some y =>
    simp only [t,Option.bind] at h
    have m := closed _ _ _ _ _ _ s t
    obtain ⟨q,g⟩ := invariant b v letters ((exactRun ..).mp (projection _ _ _ _ _ _ t)) ok
    refine ⟨y,rfl,h,q,g,⟨m,?_,?_,?_⟩,fun _ e => Option.some.inj e.symm⟩
    · rw [m.2.2]; rfl
    · rw [m.2.1]; exact payment_balance _ _ q
    obtain ⟨a,l,_,_,all⟩ := q.2
    exact ⟨a,l,fun k => by rw [m.1 k,all k]⟩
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
