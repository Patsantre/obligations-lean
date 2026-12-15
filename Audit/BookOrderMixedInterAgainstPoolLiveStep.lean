import Audit.BookOrderMixedInterAgainstPoolLiveBook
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
variable (p : Plan P) (w : State P) (z : Reading p.a.history.price)
def admissible (l : Setoff.Result P) :=
  let b := book p w
  let k := passive p
  let t := p.a.cut
  let u := used p l
  let prior := total k w.journal
  let whole := z.state.account.remaining
  (sourceBook b [p.a.history.notice.id]).records = w.rows ∧
  active p ≠ k ∧ (∀ m ∈ l.entries, m.declaration = p.a.history.notice.id) ∧
  prior = marked .offset z.stock ∧ u ≤ z.state.account.holderBalance ∧ (0 < u → p.a.history.notice.recipient = z.state.account.holder) ∧
  (∃ i j, b.remaining (active p) t t = .ok i ∧ l.remaining (active p) t = .ok j ∧ j + u = i) ∧
  (∃ i j, b.remaining k t t = .ok i ∧ l.remaining k t = .ok j ∧
    j + u = i ∧ i = whole)

def checkBalances (l : Setoff.Result P) :=
  let b := book p w
  let k := passive p
  let t := p.a.cut
  let u := used p l
  let prior := total k w.journal
  let whole := z.state.account.remaining
  decide ((sourceBook b [p.a.history.notice.id]).records = w.rows ∧ active p ≠ k) &&
    l.entries.all (fun m => decide (m.declaration = p.a.history.notice.id)) &&
    decide (prior = marked .offset z.stock ∧ u ≤ z.state.account.holderBalance ∧ (0 < u → p.a.history.notice.recipient = z.state.account.holder)) &&
    (match b.remaining (active p) t t,l.remaining (active p) t with
      | .ok i,.ok j => decide (j + u = i)
      | _,_ => false) &&
    (match b.remaining k t t,l.remaining k t with
      | .ok i,.ok j => decide (j + u = i ∧ i = whole)
      | _,_ => false)

theorem balances_exact (l : Setoff.Result P) : checkBalances p w z l = true ↔ admissible p w z l := by
  simp only [checkBalances,admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  generalize (book p w).remaining (active p) p.a.cut p.a.cut = x
  generalize l.remaining (active p) p.a.cut = y
  generalize (book p w).remaining (passive p) p.a.cut p.a.cut = z
  generalize l.remaining (passive p) p.a.cut = t
  cases x <;> cases y <;> cases z <;> cases t <;> simp

end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
