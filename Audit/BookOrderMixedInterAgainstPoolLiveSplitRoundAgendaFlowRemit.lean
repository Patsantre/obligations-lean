import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowLines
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
variable (w : State P) (x : Funds.Transfer P)

def update (l : Funds.Ledger P) : State P :=
  let r := {w.book.page.record with sheet := l.sheet,through := l.through,seen := l.seen}
  let j := {w.book with page.record := r}
  ⟨j,l.claims,x :: w.sent,w.retained⟩

theorem paidDown (l : Funds.Ledger P) (h : remit (ledger w) x = some l) :
    deduct x w.debts = some l.claims ∧ l.through = x.time ∧ l.seen = x.id :: w.book.page.record.seen := by
  unfold remit at h
  split at h
  · cases e : deduct x (ledger w).claims with
    | none => simp [e] at h
    | some ds =>
      simp only [e,bind,Option.bind] at h
      repeat' first | split at h | contradiction
      all_goals cases Option.some.inj h; exact ⟨e,rfl,rfl⟩
  contradiction

theorem remit_safe {b : Base P} {v : Evidence} {rows : Rows P}
    (l : Funds.Ledger P) (s : safe b v rows w) (h : remit (ledger w) x = some l) :
    safe b v rows (update w x l) ∧ principal (update w x l) = principal w := by
  obtain ⟨⟨sound,pair,rs⟩,a,alloc,ret,bal,all⟩ := s
  obtain ⟨sound',_,_,_,_,sub,_,fresh,eq,_⟩ := remitted (ledger w) x l sound h
  have reduced := (paidDown w x l h).1
  refine ⟨⟨⟨sound',pair,rs⟩,a,alloc,ret,?_,?_⟩,?_⟩
  · simp only [update,volume,BatchPayments.sum,ledger] at sub bal ⊢
    omega
  · intro k
    have line := perClaim _ _ _ reduced k
    have r := all k
    simp only [update,paidFor,BatchPayments.sum] at r ⊢
    omega
  simp only [principal,update,gross,openAmount,credits,offsets,mergers,newCash,
    BatchPayments.sum,ledger,outstanding] at fresh eq ⊢
  omega

theorem unchanged {n : Nat} (l : Funds.Ledger P) (s : sound n w.book.page.record.sheet)
    (h : remit (ledger w) x = some l) (already : x.kind ≠ .redirected) :
    (update w x l).book.page.record.sheet = w.book.page.record.sheet :=
  (remitted (ledger w) x l s h).2.2.2.2.2.2.2.2.2 already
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
