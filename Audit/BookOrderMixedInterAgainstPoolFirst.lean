import Audit.BookOrderMixedInterAgainstPoolJournal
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
variable {a : Case P} (f : PostingStatement.Facts a)
def opening : State P := ⟨a.history.other.records,[],[]⟩
def exactPlan (o : Output P) : Plan P :=
  ⟨a,o,f.d,some ⟨f.s.account.holder,f.asked,AssignedSetoff.intersect f.g.part f.range,
    f.counter,a.history.basis.arisen,f.dates⟩⟩

theorem faithful (o : Output P) (v : verified a o) (used : 0 < o.applied) :
    prepare a = some (exactPlan f o) := by
  apply (prepared ..).mpr
  refine ⟨o,v,?_⟩
  have prod := (AssignedExecution.exact _ _ v.1).mp v.2.1
  obtain ⟨s,t,_,_,_,_,holder,_⟩ := state _ _ v.1 prod
  cases Except.ok.inj (t.symm.trans f.state)
  simp [expand,f.snap,details,Nat.ne_of_gt used,f.find,f.active,f.passive,
    f.calendar,Except.toOption,holder,exactPlan]

theorem initialPost (o : Output P) (v : verified a o) :
    post (exactPlan f o) (opening (a := a)) = .ok o.ledger := by
  have run := (AssignedExecution.exact _ _ v.1).mp v.2.1
  have permitted := (PostingStatement.criterion f o.ledger).mp ⟨o,run,rfl⟩
  exact (selected _ _ _ _ _).mpr permitted.1

theorem firstAmount (f : PostingStatement.Facts a) (p : Plan P) (ok : prepare a = some p)
    (l : Setoff.Result P) (run : post p (opening (a := a)) = .ok l) :
    used p l = p.alone.applied := by
  obtain ⟨same,v,_,idle⟩ := corresponds _ _ ok
  by_cases zero : p.alone.applied = 0
  · rw [post,(idle.mpr zero)] at run
    cases run
    rw [zero]; rfl
  have eq := Option.some.inj (ok.symm.trans (faithful f p.alone v (Nat.pos_of_ne_zero zero)))
  have orig := initialPost f p.alone v
  rw [← eq] at orig
  cases Except.ok.inj (run.symm.trans orig)
  obtain ⟨_,_,id,_⟩ := state _ _ v.1 ((AssignedExecution.exact _ _ v.1).mp v.2.1)
  rw [used,AssignedSetoff.Result.applied,id,same]
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
