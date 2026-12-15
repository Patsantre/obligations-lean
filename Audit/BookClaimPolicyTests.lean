import Audit.BookClaimPolicyRun
namespace Obligations.Audit.BookClaimPolicyTests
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

open BookClaimPolicy
open BookClaimPolicyRun

theorem execute (pos : 0 < k) (a : Reading)
    (yes : ¬ (a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity)) :
    post (file k z s law pact) a = Except.mapError AssignedSetoff.Issue.history
      (Setoff.postAssigned (l k z s) (req k z k s law pact) buyer (day 20)) := by
  let x := file k z s law pact
  have e : AssignedSetoff.eligible a x.notice x.counter x.basis x.cut (some u.money.whenPaid) = .ok k := by
    change BookClaimBookDates.eligible k z law pact s a = .ok k
    rw [BookClaimBookDates.timing]
    cases s <;> cases a <;> first | rfl | simp  at yes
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
  rfl

theorem agree (pos : 0 < k) (le : z ≤ 29*k) (a : Reading) :
    agreement k z s law pact a := by
  by_cases bar : a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity
  · exact BookClaimCreditsAgreement.agree k z s law pact pos le a bar
  by_cases veto : law = some true ∨ pact = some true
  · have h : BookProhibit.clear law pact = some false := by rw [BookProhibit.veto,if_pos veto]
    have old : BookClaimSetoff.posted s law pact a = .ok 0 :=
      (BookClaimSetoffJoint.one ..).mpr (.inl ⟨rfl,.inr (.inr veto)⟩)
    unfold agreement readBack
    rw [execute k z s law pact pos a bar,vetoed k z k s law pact pos h,old]
    change some (0,check k z 0 (file k z s law pact).prior) = some (k*0,true)
    rw [BookClaimCreditsAgreement.passed k z s law pact pos le,Nat.mul_zero]
  by_cases missing : law = none ∨ pact = none
  · have h : BookProhibit.clear law pact = none := by
      rw [BookProhibit.veto,if_neg veto,if_pos missing]
    have no := incomplete k z k s law pact pos le pos (Nat.le_refl _) h
    unfold agreement readBack
    rw [execute k z s law pact pos a bar,BookClaimSetoff.verify,BookClaimSetoff.decision,
      if_neg (show ¬ (a = .sarbash2016 ∨ (a = .inclusive322 ∧ s = .maturity) ∨
        law = some true ∨ pact = some true) by
          rintro (b|c|d)
          · exact bar (.inl b)
          · exact bar (.inr c)
          · exact veto d),if_pos missing]
    cases e : Setoff.postAssigned (l k z s) (req k z k s law pact) buyer (day 20) with
    | error _ => rfl
    | ok out => exact False.elim (no out e)
  have resolve : ∀ x : Option Bool, x ≠ some true → x ≠ none → x = some false := by
    rintro (_|(_|_)) <;> simp
  rw [resolve law (fun h => veto (.inl h)) (fun h => missing (.inl h)),
    resolve pact (fun h => veto (.inr h)) (fun h => missing (.inr h))]
  exact BookClaimSelectionCheck.agree k z s pos le a



theorem joint (t : Trial data) (a : Reading) (used : Nat) (done : Bool) :
    (readBack t.k t.z s law pact a = some (used,true) ∧
      (done = true ↔ 30*t.k-t.z-used = 0)) ↔
    ∃ q, BookClaimSetoffJoint.outcome s law pact a t q used done := by
  have l := (balances t).2.2.2
  exact reconcile t s _ _ a (agree t.k t.z s law pact t.pos (by omega) a) used done


end Obligations.Audit.BookClaimPolicyTests
