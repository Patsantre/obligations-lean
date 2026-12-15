import Audit.BookOrderMixedInterAgainstShares
import Audit.BookOrderMixedInterAgainstReceipt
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
variable (a : Case P) (o : Output P)
theorem recipient (ok : verified a o) (used : 0 < o.applied) :
    a.history.notice.recipient = o.holder ∧
    ∃ d, AssignedExecution.restored a d ∧ AssignedExecution.frame a o d ∧
      AssignedExecution.posted a o d := by
  obtain ⟨d,g,b,v⟩ := AssignedExecution.positive a o ok.2.1 used
  exact ⟨v.1,d,g,b,v⟩

theorem singleUse (ok : verified a o) :
    SetoffPostingConsistency.volume a.history.notice.id o.ledger.book.records = 2 * o.applied ∧
    (∀ m ∈ o.ledger.entries, SetoffPostingConsistency.UnitsExcluded o.ledger m) ∧
    (a.history.notice.active.limitationExpired.atTime a.cut = some true → o.applied = 0) := by
  have h := (AssignedExecution.exact a o ok.1).mp ok.2.1
  obtain ⟨_,_,id,_⟩ := state a o ok.1 h
  refine ⟨?_,AssignedBar.noReuse a o h,?_⟩
  · rw [AssignedSetoff.Result.applied,id]; exact AssignedBar.volume a o h
  intro bar
  have e := AssignedBar.barred a o ok.1 h (by rw [ok.1.2]; exact bar)
  simp [AssignedSetoff.Result.applied,Setoff.Result.applied,e]

theorem unique (p : Output P) (h : verified a o) (g : verified a p) : o = p :=
  AssignedExecution.unique a h.1 o p h.2.1 g.2.1

variable (f : File P) (mode : AssignedSetoff.Reading) (test : Output P → Bool)
def check := timed (keys f) fun c => reliable f && accepted (input f mode c) test

def supported (r : Relation) :=
  reliable f = true ∧ ∃ z, verified (input f mode (stamp (keys f) r)) z ∧ test z = true

theorem check_exact {r : Relation} (hr : chronological r) :
    (check f mode test).run r = true ↔ supported f mode test r := by
  rw [check,timed_exact hr,Bool.and_eq_true,accepted_exact]; rfl

theorem actualAddress {r : Relation} {z : Output P}
    (ok : verified (input f mode (stamp (keys f) r)) z) (used : 0 < z.applied) :
    f.statement.recipient = z.holder :=
  (recipient _ _ ok used).1

def primary := check f .sarbash2016 test
def laterPractice := check f .plenum54 test

theorem primary_exact {r : Relation} (hr : chronological r) :
    (primary f test).run r = true ↔ supported f .sarbash2016 test r :=
  check_exact f _ test hr
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
