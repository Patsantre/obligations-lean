import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleRun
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

def matched (w : Register P) :=
  valid w.core w.rights ∧
  volume w.actual = volume w.core.sent ∧ newCash w.actual = newCash w.core.sent

theorem payment (w z : Flow.State P) (x : Funds.Transfer P)
    (h : Flow.step b v letters w (.send x) = some z) :
    deduct x w.debts = some z.debts ∧ z.sent = x :: w.sent := by
  cases a : remit (ledger w) x with
  | none => simp [Flow.step,a] at h
  | some l =>
    simp [Flow.step,a] at h
    subst z
    exact ⟨(paidDown w x l a).1,rfl⟩

theorem sent_same (w z : Flow.State P) (x : Round.Event P)
    (h : Flow.step b v letters w (.ordinary x) = some z) : z.sent = w.sent := by
  cases t : Round.step b letters w.book x with
  | none => simp [Flow.step,t] at h
  | some j =>
    simp only [Flow.step,t,Option.bind] at h
    cases x with
    | transfer | offset => cases Option.some.inj h; rfl
    | wire y =>
      cases q : j.receipts.head? with
      | none => simp [Flow.append,q] at h
      | some a =>
        cases g : resolve b.origin.history.price.chain.base.claim.debtor v a <;>
          simp [Flow.append,q,g] at h
        subst z
        rfl

theorem step_safe (w z : Register P) (x : Entry P) (s : matched w)
    (h : step b v letters w x = some z) : matched z := by
  obtain ⟨ok,m,n⟩ := s
  cases x with
  | cede d =>
    simp only [step] at h
    split at h
    · rename_i pass
      have cap := of_decide_eq_true ((Bool.and_eq_true ..).mp pass).2
      cases Option.some.inj h
      exact ⟨fun i => (deed_exact w.rights d cap i d.buyer).1.trans (ok i),m,n⟩
    contradiction
  | ordinary x =>
    cases e : Flow.step b v letters w.core (.ordinary x) <;> simp [step,e] at h
    subst z
    have q := sent_same _ _ _ _ _ _ e
    exact ⟨accrued _ _ _ _ _ _ _ ok e,m.trans (congrArg volume q.symm),
      n.trans (congrArg newCash q.symm)⟩
  | pay x p =>
    simp only [step] at h
    split at h
    · rename_i pass
      have cap := of_decide_eq_true ((Bool.and_eq_true ..).mp pass).2
      cases e : Flow.step b v letters w.core (.send x) <;> simp [e] at h
      subst z
      obtain ⟨a,t⟩ := payment _ _ _ _ _ _ e
      refine ⟨?_,?_,?_⟩
      · intro i
        have g := debit_total _ _ _ _ cap i
        have l := perClaim _ _ _ a i
        rw [ok] at g
        simp only [eq_comm (a := paymentKey x) (b := i)] at l
        exact Nat.add_right_cancel (g.trans l.symm)
      · simp only [volume,BatchPayments.sum,t] at m ⊢
        rw [m]
      simp only [newCash,BatchPayments.sum,t] at n ⊢
      rw [n]
    contradiction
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
