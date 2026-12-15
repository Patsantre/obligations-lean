import Audit.BookOrderMixedInterAgainstBridge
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
namespace OriginSale
variable (q : Request P) (v : Before) {r : Relation} {test : Output P → Bool}
local notation "F" => file q
local notation "C" => stamp (Against.keys F) r

theorem beforeService (hr : chronological r) (m : matchesBoth q v r test)
    (p : Ticket P) (mem : p ∈ q.cash) : r (point p,service F) = true := by
  have clock := m.1
  unfold scope at clock
  have h := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp clock).1 p mem
  have hit : point p ∈ Against.keys F :=
    (included q.sale q.unit q.opening q.complete q.due q.cash (other q) q.basis q.notice p mem).1
  exact (reflects hr _ _ _ hit (show service F ∈ Against.keys F from .head _)).symm.trans h

theorem uniqueBefore (w : Before) (t : Output P → Bool)
    (h : matchesBoth q v r test) (k : matchesBoth q w r t) : v = w := by
  obtain ⟨_,_,_,x,a,⟨u,b⟩,_⟩ := h
  obtain ⟨_,_,_,y,c,⟨l,d⟩,_⟩ := k
  cases unique _ x y a c
  cases v; cases w
  simp only at u b l d
  cases u.symm.trans l
  cases b.symm.trans d
  rfl

theorem delta (m : matchesBoth q v r test) :
    ∃ z o, Titles.Former.history q.sale [] (cut q) q.book q.cash r z ∧
      verified (input F .sarbash2016 C) o ∧ test o = true ∧
      z.out.remaining q.sale.source.target (cut q) = .ok (o.retained + o.holderRemaining + o.applied) ∧
      o.ledger.remaining q.sale.source.target (input F .sarbash2016 C).cut =
        .ok (o.retained + o.holderRemaining) ∧
      (0 < o.applied → q.notice.recipient = o.holder) := by
  obtain ⟨_,⟨z,a,_,bal⟩,_,o,k,⟨u,t⟩,ok⟩ := m
  refine ⟨z,o,a,k,ok,?_,k.2.2,actualAddress F .sarbash2016 (r := r) k⟩
  rw [AssignedSetoff.sharesAfterSetoff,u,t]
  exact bal
end OriginSale
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
