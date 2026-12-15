import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowSequential
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowCheck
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
theorem splitTrace (w z : State P) (xs ys : List (Event P)) :
    Trace b v letters w (xs ++ ys) z ↔
      ∃ y, Trace b v letters w xs y ∧ Trace b v letters y ys z := by
  simp only [← exactRun,run_append]
  cases run b v letters w xs <;> simp

theorem atPrefix {w z : State P} {rows : Rows P} (xs ys : List (Event P))
    (h : Trace b v letters w (xs ++ ys) z) (s : safe b v rows w) :
    ∃ y, run b v letters w xs = some y ∧ run b v letters y ys = some z ∧
      safe b v rows y ∧ payments y ∧ principal y = principal w ∧
      ∀ y', run b v letters w xs = some y' → y' = y := by
  obtain ⟨y,left,right⟩ := (splitTrace ..).mp h
  have eq := (exactRun ..).mpr left
  obtain ⟨ok,same⟩ := invariant _ _ _ left s
  exact ⟨y,eq,(exactRun ..).mpr right,ok,payment_balance _ _ ok,same,
    fun _ e => Option.some.inj (e.symm.trans eq)⟩

theorem funded {w z : State P} {rows : Rows P} (xs ys : List (Event P)) (x : Funds.Transfer P)
    (h : Trace b v letters w (xs ++ .send x :: ys) z) (s : safe b v rows w) :
    ∃ y a, run b v letters w xs = some y ∧
      allocate b.origin.history.price.chain.base.claim.debtor v y.book.receipts = some a ∧
      0 < x.units ∧ paidFor (paymentKey x) y.sent + x.units ≤ claimsFor (paymentKey x) a.claims := by
  obtain ⟨y,left,right⟩ := (splitTrace ..).mp h
  obtain ⟨q,a,e,_,_,all⟩ := (invariant _ _ _ left s).1
  cases right with
  | @send _ _ _ l _ p _ =>
    have proper := (remitted (ledger y) x l q.1 p).2
    have line := perClaim _ _ _ (paidDown _ _ _ p).1 (paymentKey x)
    simp only [if_true] at line
    refine ⟨y,a,(exactRun ..).mpr left,e,proper.2.2.1,?_⟩
    rw [← all]
    omega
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
