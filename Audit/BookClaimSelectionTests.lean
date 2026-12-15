import Audit.BookClaimSelectionCheck
namespace Obligations.Audit.BookClaimSelectionTests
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
open BookClaimSelectionPost
open BookClaimBookCheck
open BookClaimSelectionDay

theorem joint (t : Trial data) (a : Reading) (used : Nat) (done : Bool) :
    (readBack t.k t.z s (some false) (some false) a = some (used,true) ∧
      (done = true ↔ 30*t.k-t.z-used = 0)) ↔
    ∃ q, BookClaimSetoffJoint.outcome s (some false) (some false) a t q used done := by
  have l := (balances t).2.2.2
  exact reconcile t s _ _ a (BookClaimSelectionCheck.agree t.k t.z s t.pos (by omega) a) used done

theorem witness (pos : 0 < k) (le : z ≤ 29*k) (nw : 0 < w) (bound : w ≤ k)
    (a : Reading) (yes : enabled s (some false) (some false) a) :
    ∃ out, post (capped k z w s) a = .ok out ∧ out.applied "n" = w ∧
      check k z w out = true ∧ BookClaimConcurrentJoint.outcome out.book k z w ∧
      (out.remaining main (day 20) = .ok 0 ↔ z = 29*k ∧ w = k) := by
  refine ⟨issued k z w s, BookClaimSelectionPost.run k z w s pos le nw bound a yes,
    ?_, BookClaimSelectionCheck.verifiedPost k z w s pos le nw bound,
    BookClaimConcurrentJoint.joint k z w s _ _ pos le bound,
    closure k z w s _ _ pos le bound⟩
  change 0+w=w
  omega

end Obligations.Audit.BookClaimSelectionTests
