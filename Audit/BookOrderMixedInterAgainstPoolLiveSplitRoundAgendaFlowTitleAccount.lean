import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleAudit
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
namespace Agenda
namespace Funds
namespace Flow
namespace Title
variable (k : Key P) (p : P)

def outgoing : Entry P → Nat
  | .cede d => if k = d.key ∧ p = d.seller then d.units else 0
  | .pay x q => if k = paymentKey x ∧ p = q then x.units else 0
  | .ordinary _ => 0

def incoming : Entry P → Nat
  | .cede d => if k = d.key ∧ p = d.buyer then d.units else 0
  | _ => 0

def originAmount (w : Register P) :=
  if original k = p then claimsFor k w.core.debts + paidFor k w.core.sent else 0

def held (w : Register P) := balance p (w.rights k)

variable (b : Base P) (v : Evidence) (letters : List (Letter P))

theorem account_step (w z : Register P) (x : Entry P) (h : step b v letters w x = some z) :
    held k p z + outgoing k p x + originAmount k p w =
      held k p w + incoming k p x + originAmount k p z := by
  cases x with
  | cede d =>
    simp only [step] at h
    split at h
    · rename_i pass
      have cap := of_decide_eq_true ((Bool.and_eq_true ..).mp pass).2
      cases Option.some.inj h
      exact congrArg (· + originAmount k p w) (deed_exact w.rights d cap k p).2
    contradiction
  | ordinary x =>
    cases e : Flow.step b v letters w.core (.ordinary x) <;> simp [step,e] at h
    subst z
    have q := sent_same _ _ _ _ _ _ e
    have a := ordinary_added _ _ _ _ _ _ e k
    simp only [held,outgoing,incoming,originAmount,accrue,balance,BatchPayments.sum,q]
    split <;> omega
  | pay x q =>
    simp only [step] at h
    split at h
    · rename_i pass
      have cap := of_decide_eq_true ((Bool.and_eq_true ..).mp pass).2
      cases e : Flow.step b v letters w.core (.send x) <;> simp [e] at h
      subst z
      obtain ⟨a,t⟩ := payment _ _ _ _ _ _ e
      have g := debit_exact _ _ _ _ cap k p
      have l := perClaim _ _ _ a k
      simp only [held,outgoing,incoming,originAmount,t,paidFor,BatchPayments.sum]
      rw [g]
      split <;> omega
    contradiction

theorem account (w z : Register P) (xs : List (Entry P))
    (h : run b v letters w xs = some z) :
    held k p z + BatchPayments.sum (outgoing k p) xs + originAmount k p w =
      held k p w + BatchPayments.sum (incoming k p) xs + originAmount k p z := by
  induction xs generalizing w with
  | nil => cases Option.some.inj h; rfl
  | cons x xs ih =>
    cases t : step b v letters w x with
    | none => simp [run,t] at h
    | some y =>
      simp only [run,t,Option.bind] at h
      have g := account_step k p _ _ _ _ _ _ t
      have l := ih _ h
      simp only [BatchPayments.sum]
      omega
theorem fromOpening (w : Flow.State P) (z : Register P) (xs : List (Entry P))
    (fresh : w.sent = []) (h : run b v letters (init w) xs = some z) :
    held k p z + BatchPayments.sum (outgoing k p) xs =
      BatchPayments.sum (incoming k p) xs + originAmount k p z := by
  have a := account k p b v letters _ _ _ h
  have eq : held k p (init w) = originAmount k p (init w) := by
    simp [held,balance,init,start,originAmount,fresh,paidFor,BatchPayments.sum]
  rw [eq] at a
  omega

theorem individual {f : Flow.File P} {mode : AssignedSetoff.Reading}
    {plan : List (Instruction P)} {r : Relation} {z : Register P}
    (h : soundRun f mode plan r z) :
    ∃ xs, weave plan (script (stamp (keys f) r) f).actions = some xs ∧
      ∀ i q, held i q z + BatchPayments.sum (outgoing i q) xs =
        BatchPayments.sum (incoming i q) xs + originAmount i q z := by
  obtain ⟨_,u,_,l,_,s,_,xs,j,all⟩ := h
  obtain ⟨y,e,t,_⟩ := all xs [] (List.append_nil _).symm
  cases Option.some.inj t
  exact ⟨xs,j,fun i q => fromOpening i q _ _ _ (initialState (closing f.docket) u l.plan.a s) _ _ rfl e⟩
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
