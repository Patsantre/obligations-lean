import Audit.BookClaimSelectionStage
namespace Obligations.Audit.BookClaimSelectionWrite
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

theorem postOne (pos : 0 < k) (le : z ≤ 29*k) (nw : 0 < w) (bound : w ≤ k)
    (n : Setoff.Notice String) (id : n.id = "n") (cap : n.limit = some w)
    (act : n.active.target = reverseKey) (pas : n.passive.target = main) :
    (stage k n (some true)).post (start k z s law pact) (day 20) =
      .ok (BookClaimSelectionStage.finish k z w s law pact) := by
  obtain ⟨p,_,_,_,a⟩ := BookClaimHistoryRead.read k z s law pact pos le
  change (ledger k z s law pact).history main (day 20) (day 20) = .ok (passiveHist k z) at p
  change (ledger k z s law pact).history reverseKey (day 20) (day 20) = .ok (activeHist k s) at a
  have notZero : (some w).any (· ≤ (start k z s law pact).applied n.id) = false := by
    change decide (w ≤ 0) = false
    simp [Nat.not_le.mpr nw]
  have bookEq : (start k z s law pact).book = ledger k z s law pact := rfl
  simp only [Stage.post,Stage.postWithOrder,stage,cap,notZero,Bool.false_eq_true,if_false,
    okBind,doneBind,act,pas,bookEq,p,a,activeOpen k s pos,passiveOpen k z pos le]
  split
  · rename_i h
    simp only [passiveHist,first,front] at h
    split at h <;> split at h <;> exact Bool.noConfusion (show false = true from h)
  · have used : (start k z s law pact).applied n.id = 0 := rfl
    have nz := Nat.ne_of_gt nw
    simp only [used,available k z w le bound,beq_iff_eq,nz,if_false,doneBind,
      show (some true).isNone = false from rfl,Bool.false_eq_true]
    rw [cap]
    erw [applyOne k z w le nw bound (f := verify k z w s law pact)]
    · rcases n with ⟨name,rest⟩
      dsimp only at id
      subst name
      erw [via _ (allowed k z w s law pact le bound)]
      exact validated k z w s law pact pos le bound
    · rfl

end Obligations.Audit.BookClaimSelectionWrite
