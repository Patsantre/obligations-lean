import Audit.BookClaimConcurrentEvents
namespace Obligations.Audit.BookClaimConcurrentOrder
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents
open BookClaimCreditsRead
open BookClaimConcurrent
open BookClaimConcurrentRun
open BookClaimConcurrentBook
open BookClaimConcurrentCalendar
variable (k z w : Nat)
open BookClaimConcurrentEvents

theorem capacity (p : Portion) (x y b : Nat) (h : x ≤ y) :
    (min p.hi x - p.lo) + (min p.hi b - max p.lo y) ≤ p.hi-p.lo := by
  omega

theorem changeAt (p : Portion) (x y a b : Nat) (h : x ≤ y) :
    window p x y a - window p x y b =
      (min p.hi b - max p.lo y) - (min p.hi a - max p.lo y) := by
  have := capacity p x y b h
  unfold window
  omega

theorem independent (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k)
    (p : Portion) (ord : p.lo ≤ p.hi) :
    left p (early k z) - left p (paidOnly k z) =
      left p (offsetOnly k z w) - left p (together k z w) := by
  obtain ⟨a,b⟩ := shifted k z w pos le bound p ord
  obtain ⟨c,d⟩ := original k z pos le p ord
  unfold early paidOnly
  rw [a,b,c,d,changeAt p z (30*k) _ _ (by omega),changeAt p (z+w) (30*k) _ _ (by omega)]

end Obligations.Audit.BookClaimConcurrentOrder
