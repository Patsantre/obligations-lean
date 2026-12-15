import Audit.BookOrderMixedInterAgainstPoolLiveSplitJoint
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
def constructed (a : Case P) (w : Carry P) (s : Step P) :=
  eligible a ∧ ∃ (z : Reading a.history.price), ∃ opt,
    replay a.history.price a.cut (w.prior a.history.notice.passive.target) z ∧
    current a w z = true ∧ params a z = some opt ∧
    s = ⟨⟨a,(),duty a.history.price a.cut z,opt⟩,z⟩

theorem independent (a : Case P) (w : Carry P) (s : Step P) :
    Live.prepare a w = some s ↔ constructed a w s := by
  by_cases p : eligible a
  · cases e : evaluate a.history.price a.cut (w.prior a.history.notice.passive.target) with
    | none => simp [Live.prepare,p,e,constructed,← evaluate_exact]
    | some z =>
      cases c : current a w z <;> cases t : params a z <;>
        simp [Live.prepare,p,e,c,t,constructed,← evaluate_exact]
      exact eq_comm
  simp [Live.prepare,p,constructed]

theorem inactive (a : Case P) (z : Reading a.history.price) (h : z.state.account.holderBalance = 0) :
    params a z = some none := by
  cases e : grant z <;> simp [params,e,h]
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
