import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundTotals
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
variable (b : Base P) (letters : List (Letter P))
theorem post_total {n : Nat} (w z : Page P) (q : Request P) (h : posted b w q z)
    (v : sound n w.record.sheet) :
    ∃ p l, z.lines = ⟨p,l⟩ :: w.lines ∧ z.record.log = w.record.log ∧
      size (flatten z.record.sheet.lots) + used p l = size (flatten w.record.sheet.lots) := by
  obtain ⟨p,l,y,_,_,g,adm,_,_,rfl⟩ := h
  have x := exactAmount _ _ p l _ _ v g adm.2.2.1
  exact ⟨p,l,rfl,rfl,x.2.2.1⟩

theorem step_total (w z : Journal P) (x : Event P)
    (v : sound b.origin.history.price.chain.base.claim.quantity w.page.record.sheet)
    (h : step b letters w x = some z) : gross z = gross w := by
  cases x with
  | transfer x => exact trade_total b w z x h
  | wire x =>
    obtain ⟨ok,rfl⟩ := received b letters _ _ x h
    exact cash_total w x ok
  | offset q =>
    obtain ⟨a,_,_,posted',e,_⟩ := selected b w z letters q h
    obtain ⟨p,l,lines,log,eq⟩ := post_total a _ _ _ posted' v
    simp only [gross,openAmount,mergers,credits,offsets,lines,log,e,BatchPayments.sum]
    omega

theorem total {rows : Rows P} (w z : Journal P) (xs : List (Event P))
    (v : safe b rows w) (h : run b letters w xs = some z) : gross z = gross w := by
  induction xs generalizing w with
  | nil => cases Option.some.inj h; rfl
  | cons x xs ih =>
    cases e : step b letters w x with
    | none => simp [run,e] at h
    | some y =>
      rw [run,e] at h
      exact (ih y (advance b letters _ _ _ v e) h).trans (step_total b letters _ _ _ v.1 e)
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
