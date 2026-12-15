import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowClosing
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
variable (b : Base P) (v : Evidence) (letters : List (Letter P))
def pack (w : Round.Journal P) (a : Allocation P) : State P :=
  ⟨w,a.claims,[],a.retained⟩

def opened (w : Round.Journal P) :=
  (allocate b.origin.history.price.chain.base.claim.debtor v w.receipts).map (pack w)

theorem one {rows : Rows P} (w z : Round.Journal P) (x : Round.Event P)
    (s : Round.safe b rows w) (g : Round.step b letters w x = some z) :
    (opened b v w).bind (fun t => step b v letters t (.ordinary x)) = opened b v z := by
  have same (e : z.receipts = w.receipts)
      (no : ∀ a : Allocation P, append b v (pack w a) x z = some (pack z a)) :
      (opened b v w).bind (fun t => step b v letters t (.ordinary x)) = opened b v z := by
    unfold opened
    rw [e]
    cases allocate b.origin.history.price.chain.base.claim.debtor v w.receipts with
    | none => rfl
    | some a =>
      change step b v letters (pack w a) (.ordinary x) = _
      simp only [step,show (pack w a).book = w from rfl,g]
      exact no a
  cases x with
  | transfer x =>
    exact same (sale_safe b w z x g s.1).2.2.1 (fun _ => rfl)
  | offset q =>
    obtain ⟨_,_,_,_,eq,_⟩ := selected b w z letters q g
    exact same eq (fun _ => rfl)
  | wire x =>
    obtain ⟨ok,rfl⟩ := received b letters w z x g
    obtain ⟨_,_,r,eq,_⟩ := cash_safe w x ok s.1
    unfold opened
    rw [eq,allocate]
    cases e : allocate b.origin.history.price.chain.base.claim.debtor v w.receipts <;>
      cases t : Funds.resolve b.origin.history.price.chain.base.claim.debtor v r <;>
      simp only [step,Option.map,bind,Option.bind,pack,g,append,eq,List.head?,t,add,join,e] <;> rfl

theorem ordinary {rows : Rows P} (w : Round.Journal P) (xs : List (Round.Event P))
    (s : Round.safe b rows w) :
    (opened b v w).bind (fun t => run b v letters t (xs.map Event.ordinary)) =
      (Round.run b letters w xs).bind (opened b v) := by
  induction xs generalizing w with
  | nil => simp [run,Round.run]
  | cons x xs ih =>
    rw [Round.run,List.map]
    cases g : Round.step b letters w x with
    | none =>
      unfold opened
      cases allocate b.origin.history.price.chain.base.claim.debtor v w.receipts <;>
        simp [pack,run,step,g]
    | some y =>
      have k := ih y (Round.advance _ _ _ _ _ s g)
      rw [← show (opened b v w).bind (fun t => step b v letters t (.ordinary x)) = opened b v y from
        one b v letters w y x s g] at k
      cases e : opened b v w <;> simp [run,e] at k ⊢ <;> exact k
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
