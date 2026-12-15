import Audit.BookOrderMixedInterAgainstFile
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
abbrev Case (P : Type) := AssignedBar.Input P Setoff.Subject
abbrev Output (P : Type) := AssignedSetoff.Result P

variable (a : Case P) (o : Output P)
def read :=
  AssignedSetoff.assessOn a.history.price a.history.other a.history.basis a.history.notice
    a.reading.1 a.history.awareness a.reading.2

theorem state (d : AssignedBar.delivered a) (run : AssignedBar.produced a o) :
    ∃ s, a.history.price.chain.atTime a.cut = .ok s ∧
      o.notice = a.history.notice ∧ o.basis = a.history.basis ∧
      o.originalCreditor = a.history.price.chain.base.claim.creditor ∧
      o.originalDeal = a.history.price.chain.base.proposal.id ∧ o.holder = s.account.holder ∧
      o.retained = s.account.retained ∧ o.holderBefore = s.account.holderBalance := by
  obtain ⟨⟨cut,s,t,ok,eq⟩,_⟩ := AssignedSetoff.assessed_execution a.history.price a.history.other
    a.history.basis a.history.notice a.reading.1 a.history.awareness a.reading.2 o run
  cases Option.some.inj (t.symm.trans d.1)
  exact ⟨s,ok,eq⟩

theorem conservation (d : AssignedBar.delivered a) (run : AssignedBar.produced a o) :
    ∃ s, a.history.price.chain.atTime a.cut = .ok s ∧ o.holder = s.account.holder ∧
      o.retained + o.holderRemaining + o.applied + s.account.discharged =
        a.history.price.chain.base.claim.quantity := by
  obtain ⟨s,h,_,_,_,_,k,u,v⟩ := state a o d run
  refine ⟨s,h,k,?_⟩
  rw [AssignedSetoff.sharesAfterSetoff,u,v,ClaimTransfer.Account.holderBalance]
  have bal := s.account.balanced
  have within := s.account.withinRemaining
  omega

def remaining := o.ledger.remaining a.history.price.price.target a.cut

def verified :=
  AssignedBar.delivered a ∧ AssignedExecution.shared a o ∧
    remaining a o = .ok (o.retained + o.holderRemaining)

def accepted (test : Output P → Bool) : Bool :=
  if a.history.notice.delivered != some a.cut || a.knownThrough != a.cut then false else
  match read a with
  | .ok (some r) => (remaining a r).toOption == some (r.retained + r.holderRemaining) && test r
  | _ => false

theorem accepted_exact (test : Output P → Bool) :
    accepted a test = true ↔ ∃ z, verified a z ∧ test z = true := by
  have delivered : (a.history.notice.delivered != some a.cut || a.knownThrough != a.cut) = false ↔
      AssignedBar.delivered a := by simp [AssignedBar.delivered]
  by_cases d : AssignedBar.delivered a
  · have eq (z : Output P) : AssignedExecution.shared a z ↔ read a = .ok (some z) :=
      AssignedExecution.exact a z d
    simp only [accepted,(delivered.mpr d),Bool.false_eq_true,if_false,verified,d,eq,true_and]
    cases h : read a with
    | error => simp
    | ok z =>
      cases z with
      | none => simp
      | some z =>
        simp only [Except.ok.injEq,Option.some.injEq,and_assoc,exists_eq_left']
        cases remaining a z <;> simp [Except.toOption]
  have bad : (a.history.notice.delivered != some a.cut || a.knownThrough != a.cut) = true := by
    cases t : (a.history.notice.delivered != some a.cut || a.knownThrough != a.cut)
    · exact (d (delivered.mp t)).elim
    rfl
  simp [accepted,bad,verified,d]

theorem actual (ok : verified a o) :
    ∃ s n, a.history.price.chain.atTime a.cut = .ok s ∧ remaining a o = .ok n ∧
      n + o.applied + s.account.discharged = a.history.price.chain.base.claim.quantity := by
  obtain ⟨s,h,_,eq⟩ := conservation a o ok.1 ((AssignedExecution.exact a o ok.1).mp ok.2.1)
  exact ⟨s,_,h,ok.2.2,eq⟩
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
