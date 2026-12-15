import Audit.BookOrderMixedInterAgainstJoint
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
variable (f : File P) (c : Clock)
theorem modes {a b : Output P}
    (h : verified (input f .sarbash2016 c) a) (k : verified (input f .plenum54 c) b) :
    a.notice = b.notice ∧ a.basis = b.basis ∧ a.holder = b.holder ∧ a.retained = b.retained ∧
    a.holderBefore = b.holderBefore ∧
    a.holderRemaining + a.applied = b.holderRemaining + b.applied ∧
    (a.applied = b.applied ↔ a.holderRemaining = b.holderRemaining) := by
  obtain ⟨x,hx,na,ba,_,_,ha,ra,ua⟩ :=
    state _ _ h.1 ((AssignedExecution.exact _ _ h.1).mp h.2.1)
  obtain ⟨y,hy,nb,bb,_,_,hb,rb,ub⟩ :=
    state _ _ k.1 ((AssignedExecution.exact _ _ k.1).mp k.2.1)
  have e : x = y := Except.ok.inj (hx.symm.trans hy)
  subst y
  have bal := AssignedSetoff.sharesAfterSetoff a
  have bal' := AssignedSetoff.sharesAfterSetoff b
  have v := ua.trans ub.symm
  exact ⟨na.trans nb.symm,ba.trans bb.symm,ha.trans hb.symm,ra.trans rb.symm,v,by omega,by omega⟩

def compare (test : Output P → Output P → Bool) :=
  timed (keys f) fun t => reliable f &&
    accepted (input f .sarbash2016 t) fun a => accepted (input f .plenum54 t) (test a)

theorem compare_exact {r : Relation} (hr : chronological r) (test : Output P → Output P → Bool) :
    (compare f test).run r = true ↔ reliable f = true ∧
      ∃ a b, verified (input f .sarbash2016 (stamp (keys f) r)) a ∧
        verified (input f .plenum54 (stamp (keys f) r)) b ∧ test a b = true := by
  simp only [compare,timed_exact hr,Bool.and_eq_true,accepted_exact]
  exact ⟨fun ⟨v,a,h,b,g,t⟩ => ⟨v,a,b,h,g,t⟩,fun ⟨v,a,b,h,g,t⟩ => ⟨v,a,h,b,g,t⟩⟩

theorem discrepancy {r : Relation} (hr : chronological r)
    (diff : (compare f (fun a b => decide (a.applied ≠ b.applied))).run r = true) :
    ¬ ∃ z, verified (input f .sarbash2016 (stamp (keys f) r)) z ∧
      verified (input f .plenum54 (stamp (keys f) r)) z := by
  obtain ⟨_,a,b,u,v,ne⟩ := (compare_exact f hr _).mp diff
  rintro ⟨z,m,n⟩
  have eq := (unique _ a z u m).trans (unique _ z b n v)
  exact of_decide_eq_true ne (congrArg AssignedSetoff.Result.applied eq)
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
