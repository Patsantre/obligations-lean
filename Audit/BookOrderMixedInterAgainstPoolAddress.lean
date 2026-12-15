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
variable {b : Batch P} {mode : AssignedSetoff.Reading} {c : Clock}
    {w : State P} {qs : List (Request P)} {z : Report P}

theorem addressedLines (h : Trace b mode c w qs z) :
    z.lines.map (fun x => x.plan.a.history.notice.id) = qs.map (fun q => q.notice.id) ∧
    ∀ x ∈ z.lines, ∃ q ∈ qs, x.plan.a = request b q mode c ∧
      verified x.plan.a x.plan.alone ∧ used x.plan x.out ≤ x.plan.alone.applied ∧
      (0 < used x.plan x.out → q.notice.recipient = x.plan.alone.holder) := by
  induction h with
  | nil => simp
  | @step w q qs p l last ls prep _ ok _ ih =>
    obtain ⟨eq,v,_⟩ := corresponds _ _ prep
    constructor
    · simp only [List.map,eq,ih.1]; rfl
    intro x m
    rcases List.mem_cons.mp m with rfl|u
    · exact ⟨q,.head _,eq,eq.symm ▸ v,ok.2.2.2.1,addressed _ _ _ prep ok⟩
    obtain ⟨i,k,g⟩ := ih.2 x u
    exact ⟨i,.tail _ k,g⟩

theorem noMissing (h : explains b mode c z) (q : Request P) (m : q ∈ b.requests) :
    q.notice.id ∈ z.lines.map (fun x => x.plan.a.history.notice.id) := by
  rw [(addressedLines h.2.2.1).1]
  exact List.mem_map_of_mem (fun v => v.notice.id) ((memSort b c q b.requests).mpr m)

theorem respectsBar (h : explains b mode c z) (x : Line P) (m : x ∈ z.lines)
    (bar : x.plan.a.history.notice.active.limitationExpired.atTime x.plan.a.cut = some true) :
    used x.plan x.out = 0 := by
  obtain ⟨_,_,_,v,bound,_⟩ := (addressedLines h.2.2.1).2 x m
  have zero := (singleUse _ _ v).2.2 bar
  omega
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
