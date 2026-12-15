import Audit.BookClaimPolicy
namespace Obligations.Audit.BookClaimPolicyRun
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
theorem pendingPost (pos : 0 < k) (le : z ≤ 29*k) (nw : 0 < w) (bound : w ≤ k)
    (n : Setoff.Notice String) (id : n.id = "n") (cap : n.limit = some w)
    (act : n.active.target = reverseKey) (pas : n.passive.target = main) :
    (stage k n none).post (start k z s law pact) (day 20) =
      .error (.factNeeded "n") := by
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
      show (none : Option Bool).isNone = true from rfl,if_true,Bool.false_eq_true]
    rw [cap]
    rw [← id]
    rfl

theorem collectReq (xs : Scan)
    (onReq : (req k z w s law pact).stages (l k z s) (day 20) buyer = .ok xs) :
    Setoff.collectStages (l k z s) [req k z w s law pact] (fun _ => buyer) (day 20) =
      .ok xs := by
  let n := req k z w s law pact
  have one : [n].eraseDups = [n] := rfl
  change Setoff.collectStages _ [n] _ _ = _
  simp only [Setoff.collectStages,one,BookClaimSelectionReplay.clean,List.forIn_cons,List.forIn_nil,onReq,
    bind,Except.bind,pure,Except.pure]
  simp
  rfl

theorem vetoed (nw : 0 < w) (h : BookProhibit.clear law pact = some false) :
    Setoff.postAssigned (l k z s) (req k z w s law pact) buyer (day 20) =
      .ok (file k z s law pact).prior := by
  apply (Setoff.postAssigned_iff_steps ..).mpr
  refine ⟨_,collectReq k z w s law pact _ (emptyStages k z w s law pact nw h),?_⟩
  let n := req k z w s law pact
  change replay ((Setoff.sourceBook (l k z s) [n.id]).throughDate (day 20))
    [] (file k z s law pact).prior
  rw [BookClaimSelectionReplay.clean,show (l k z s).throughDate (day 20) = l k z s from rfl]
  refine ⟨initial (l k z s),?_,rfl⟩
  rw [Setoff.PostedInSequence]

theorem incomplete (pos : 0 < k) (le : z ≤ 29*k) (nw : 0 < w) (bound : w ≤ k)
    (h : BookProhibit.clear law pact = none) (out : Setoff.Result String) :
    Setoff.postAssigned (l k z s) (req k z w s law pact) buyer (day 20) ≠ .ok out := by
  have hs := pendingStages k z w s law pact pos nw (by simp [h])
  rw [h] at hs
  intro done
  obtain ⟨xs,found,steps⟩ := (Setoff.postAssigned_iff_steps ..).mp done
  have eq := Except.ok.inj (found.symm.trans (collectReq k z w s law pact _ hs))
  subst xs
  let n := req k z w s law pact
  change replay ((Setoff.sourceBook (l k z s) [n.id]).throughDate (day 20))
    [stage k n none] out at steps
  rw [BookClaimSelectionReplay.clean,show (l k z s).throughDate (day 20) = l k z s from rfl] at steps
  obtain ⟨last,seq,_⟩ := steps
  rw [Setoff.PostedInSequence] at seq
  obtain ⟨next,run,_⟩ := seq
  have bad := pendingPost k z w s (some false) (some false) pos le nw bound n rfl rfl rfl rfl
  exact nomatch run.symm.trans bad

end Obligations.Audit.BookClaimPolicyRun
