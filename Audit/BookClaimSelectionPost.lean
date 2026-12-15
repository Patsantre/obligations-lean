import Audit.BookClaimSelectionReplay
namespace Obligations.Audit.BookClaimSelectionPost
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
open BookClaimConcurrentOrder
variable (s : Timing) (law pact : Option Bool)
open BookClaimConcurrentPayment
open BookClaimConcurrentJoint
open BookClaimConcurrentPost
open Setoff (Chunk Match)
open BookClaimSelection
open BookClaimSelectionOpen
open Setoff (portionUnits availableAmount postChunks packJournal packAvailable Stage Working)
open BookClaimSelectionPack
open BookClaimSelectionStage
open BookClaimSelectionWrite
open Setoff (Notice)
open BookClaimSelectionNotice
open BookClaimSelectionReplay
open BookClaimSetoffJoint (enabled)

def capped : BookStrict.Input String :=
  let x := file k z s (some false) (some false)
  {x with notice := {x.notice with limit := some w}}

theorem run (pos : 0 < k) (le : z ≤ 29*k) (nw : 0 < w) (bound : w ≤ k)
    (a : Reading) (yes : enabled s (some false) (some false) a) :
    post (capped k z w s) a = .ok (issued k z w s) := by
  let x := capped k z w s
  have e : AssignedSetoff.eligible a x.notice x.counter x.basis x.cut (some u.money.whenPaid) = .ok k := by
    change BookClaimBookDates.eligible k z (some false) (some false) s a = .ok k
    rw [BookClaimBookDates.timing]
    cases s <;> cases a <;> first | rfl | simp [enabled,BookClaimSetoffJoint.banned] at yes
  have eq : AssignedSetoff.activePortion x.asked k = region k := by
    change AssignedSetoff.activePortion ⟨0,k⟩ k = _
    simp [AssignedSetoff.activePortion,AssignedSetoff.intersect,region]
  have scope : x.assigned = region (30*k) := rfl
  have ok : ((region k).hi == (region k).lo || (region (30*k)).hi == (region (30*k)).lo) = false := by
    simp [region,Nat.ne_of_gt pos]
    omega
  change post x a = _
  unfold post BookStrict.recorded AssignedSetoff.postAtBoundary
  rw [e]
  simp only [okBind,eq,scope,ok,Bool.false_eq_true,if_false,doneBind]
  change Except.mapError AssignedSetoff.Issue.history
    (Setoff.postAssigned (l k z s) (request k z w s) buyer (day 20)) = _
  rw [assign k z w s pos le nw bound]
  rfl

theorem exactResult (pos : 0 < k) (le : z ≤ 29*k)
    (a : Reading) (yes : enabled s (some false) (some false) a) :
    BookClaimConcurrentTests.precise k z s a :=
  run k z k s pos le pos (Nat.le_refl _) a yes

end Obligations.Audit.BookClaimSelectionPost
