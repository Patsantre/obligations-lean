import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowRemit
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
def add (w : State P) (j : Round.Journal P) (a : Allocation P) : State P :=
  ⟨j,a.claims ++ w.debts,w.sent,a.retained+w.retained⟩

theorem add_tracked (w : State P) (j : Round.Journal P) (a y : Allocation P)
    (h : tracked w y) : tracked (add w j a) (join a y) := by
  obtain ⟨x,g,k⟩ := h
  simp only [tracked,add,join,due_append,plus,x,true_and]
  exact ⟨by omega,fun i => by have := k i; omega⟩

variable (b : Base P) (v : Evidence) (letters : List (Letter P))
def append (w : State P) (x : Round.Event P) (j : Round.Journal P) : Option (State P) := do
  match x with
  | .wire _ =>
    let r ← j.receipts.head?
    let a ← Funds.resolve b.origin.history.price.chain.base.claim.debtor v r
    return add w j a
  | _ => return {w with book := j}

theorem extend (w z : State P) (x : Round.Event P) (j : Round.Journal P) {rows : Rows P}
    (s : safe b v rows w) (g : Round.step b letters w.book x = some j)
    (h : append b v w x j = some z) :
    safe b v rows z ∧ principal z = principal w := by
  have p := Round.advance b letters _ _ _ s.1 g
  have t := step_total b letters _ _ _ s.1.1 g
  obtain ⟨prior,y,e,k⟩ := s
  cases x with
  | transfer x =>
    have eq := (sale_safe b w.book j x g prior.1).2.2.1
    cases Option.some.inj h
    exact ⟨⟨p,y,eq.symm ▸ e,k⟩,congrArg (· + newCash w.sent) t⟩
  | offset q =>
    obtain ⟨_,_,_,_,eq,_⟩ := selected b w.book j letters q g
    cases Option.some.inj h
    exact ⟨⟨p,y,eq.symm ▸ e,k⟩,congrArg (· + newCash w.sent) t⟩
  | wire x =>
    obtain ⟨ok,rfl⟩ := received b letters w.book j x g
    obtain ⟨_,_,r,eq,_⟩ := cash_safe w.book x ok prior.1
    cases a : Funds.resolve b.origin.history.price.chain.base.claim.debtor v r with
    | none => simp [append,eq,a] at h
    | some d =>
      simp [append,eq,a] at h
      subst z
      refine ⟨⟨p,join d y,?_,add_tracked _ _ _ _ k⟩,congrArg (· + newCash w.sent) t⟩
      change allocate _ _ (applyCash w.book x ok).receipts = _
      rw [eq,allocate,a]
      simp [e]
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
