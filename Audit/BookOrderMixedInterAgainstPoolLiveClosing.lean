import Audit.BookOrderMixedInterAgainstPoolLiveConservation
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
variable (t : Moment) (z : Report P) (a : Case P)
def report (z : Report P) : ReportData P Unit := ⟨z.final.core,z.lines⟩
def atClose := evaluate a.history.price t (z.final.prior a.history.notice.passive.target)
def residual (s : Reading a.history.price) :=
  (carried (report z) (AssignedExecution.book a (duty a.history.price t s))).remaining
    a.history.notice.passive.target t t

def reconciled :=
  t.before a.cut = false ∧ balances t (report z) a.history.other a.history.notice.active.target ∧
  ∃ s, atClose t z a = some s ∧ marked .offset s.stock = sum a.history.notice.passive.target z ∧
    residual t z a s = .ok s.state.account.remaining

def closeOne :=
  !t.before a.cut && equals t (report z) a.history.other a.history.notice.active.target &&
  match atClose t z a with
  | none => false
  | some s => marked .offset s.stock == sum a.history.notice.passive.target z &&
    (residual t z a s).toOption == some s.state.account.remaining

theorem close_exact : closeOne t z a = true ↔ reconciled t z a := by
  cases h : atClose t z a with
  | none => simp [closeOne,reconciled,h]
  | some s =>
    cases g : residual t z a s <;>
      simp [closeOne,reconciled,h,equals_exact,g,Except.toOption,and_assoc]

theorem outstanding (h : reconciled t z a) :
    ∃ s, atClose t z a = some s ∧ valid s ∧
      residual t z a s = .ok s.state.account.remaining ∧
      s.state.account.remaining + sum a.history.notice.passive.target z +
        marked .cash s.stock + marked .identity s.stock = a.history.price.chain.base.claim.quantity := by
  obtain ⟨_,_,s,hs,m,r⟩ := h
  have v := replay_valid _ _ _ s ((evaluate_exact ..).mp hs)
  refine ⟨s,hs,v,r,?_⟩
  obtain ⟨_,_,i,d⟩ := v.1
  have full := s.state.account.balanced
  omega
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
