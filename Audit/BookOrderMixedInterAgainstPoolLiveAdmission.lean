import Audit.BookOrderMixedInterAgainstPoolLiveAll
import Audit.BookOrderMixedInterAgainstPoolLiveResale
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
theorem prepared (a : Case P) (w : Carry P) (s : Step P) (h : prepare a w = some s) :
    s.plan.a = a ∧ eligible a ∧ valid s.cursor ∧
      replay s.plan.a.history.price s.plan.a.cut (w.prior (passive s.plan)) s.cursor := by
  by_cases p : eligible a
  · cases e : evaluate a.history.price a.cut (w.prior a.history.notice.passive.target) with
    | none => simp [prepare,p,e] at h
    | some z =>
      cases c : current a w z <;> cases t : params a z <;> simp [prepare,p,e,c,t] at h
      subst s
      have tr := (evaluate_exact ..).mp e
      exact ⟨rfl,p,replay_valid _ _ _ _ tr,tr⟩
  simp [prepare,p] at h

theorem protectedBalance (s : Step P) (w : Carry P) (l : Setoff.Result P)
    (ok : admissible s.plan w.core s.cursor l) :
    ∃ n, l.remaining (passive s.plan) s.plan.a.cut = .ok n ∧
      n = s.cursor.state.account.retained +
        (s.cursor.state.account.holderBalance - used s.plan l) ∧
      (0 < used s.plan l → s.plan.a.history.notice.recipient = s.cursor.state.account.holder) := by
  obtain ⟨_,_,_,_,cap,addr,_,_,j,_,r,e,d⟩ := ok
  refine ⟨j,r,?_,addr⟩
  have b := s.cursor.state.account.withinRemaining
  unfold ClaimTransfer.Account.holderBalance at cap ⊢
  omega
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
