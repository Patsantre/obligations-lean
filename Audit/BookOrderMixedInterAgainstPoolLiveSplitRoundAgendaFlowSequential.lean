import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowOrdinary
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

theorem ledger_update (w : State P) (x : Funds.Transfer P) (l : Funds.Ledger P)
    (h : remit (ledger w) x = some l) : ledger (update w x l) = l := by
  unfold remit at h
  split at h
  · cases e : deduct x (ledger w).claims with
    | none => simp [e] at h
    | some ds =>
      simp only [e,bind,Option.bind] at h
      repeat' first | split at h | contradiction
      all_goals
        cases Option.some.inj h
        simp [ledger,update,close,newCash,volume,BatchPayments.sum,Nat.add_comm, *]
  contradiction

def account (w : State P) : Funds.Account P := ⟨ledger w,w.retained⟩

theorem sends (w : State P) (ys : List (Funds.Transfer P)) :
    (run b v letters w (ys.map Event.send)).map account =
      (Funds.run (ledger w) ys).map (fun l => Funds.Account.mk l w.retained) := by
  induction ys generalizing w with
  | nil => rfl
  | cons y ys ih =>
    cases h : remit (ledger w) y with
    | none => simp [run,step,Funds.run,h]
    | some l =>
      simp only [List.map,run,step,Funds.run,h,Option.map,Option.bind]
      have k := ih (update w y l)
      rw [ledger_update _ _ _ h] at k
      exact k

theorem run_append (w : State P) (xs ys : List (Event P)) :
    run b v letters w (xs ++ ys) = (run b v letters w xs).bind (fun z => run b v letters z ys) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases e : step b v letters w x <;> simp [run,e,ih]

theorem sequential {rows : Rows P} (w : Round.Journal P) (xs : List (Round.Event P))
    (ys : List (Funds.Transfer P)) (f : Agenda.File P)
    (payer : f.target.debtor = b.origin.history.price.chain.base.claim.debtor) (s : Round.safe b rows w) :
    ((opened b v w).bind (fun t => run b v letters t
      (xs.map Event.ordinary ++ ys.map Event.send))).map account =
      (Round.run b letters w xs).bind (recover f v ys) := by
  have splitRun :
      (opened b v w).bind (fun t => run b v letters t (xs.map Event.ordinary ++ ys.map Event.send)) =
      ((Round.run b letters w xs).bind (opened b v)).bind (fun z => run b v letters z (ys.map Event.send)) := by
    rw [← ordinary b v letters w xs s]
    cases opened b v w <;> simp [run_append]
  rw [splitRun]
  cases Round.run b letters w xs with
  | none => rfl
  | some z =>
    simp only [opened,recover,payer,bind,Option.bind]
    cases allocate b.origin.history.price.chain.base.claim.debtor v z.receipts with
    | none => rfl
    | some a =>
      change (run b v letters (pack z a) (ys.map Event.send)).map account = _
      rw [sends]
      change (Funds.run (start z a) ys).map (fun l => Funds.Account.mk l a.retained) = _
      dsimp only
      cases Funds.run (start z a) ys <;> rfl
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
