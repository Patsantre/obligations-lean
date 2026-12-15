import Audit.BookClaimSelectionDay
namespace Obligations.Audit.BookClaimSelectionCheck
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

theorem prior (pos : 0 < k) (le : z ≤ 29*k) :
    (afterBook k z w s).remaining main (day 11) (day 20) = .ok (261*k) ∧
    (afterBook k z w s).remaining price (day 11) (day 20) = .ok (90*k) := by
  let x := afterBook k z w s
  have f : x.findDuty main = (l k z s).findDuty main := rfl
  have g : x.findDuty price = (l k z s).findDuty price := rfl
  obtain ⟨_,_,u,v,_⟩ := picks k z s (some false) (some false) pos le
  obtain ⟨_,_,first,second,_⟩ := BookClaimHistoryRead.read k z s (some false) (some false) pos le
  have h : snapshot x main (base k) 11 (front k z) :=
    history (base k) x main _ _ _ rfl rfl rfl rfl rfl rfl u (paths k z pos le).2
  have path : Path (sale k) price [BookClaimHistoryRows.f k] (sale k).case [BookClaimHistoryRows.f k].eraseDups
      (entered (sale k) [BookClaimHistoryRows.f k]) := by
    unfold sale BookClaimHistoryRows.f
    postRows
  have i : snapshot x price (sale k) 11 [BookClaimHistoryRows.f k] :=
    history (sale k) x price _ _ _ rfl rfl rfl rfl rfl rfl v path
  unfold snapshot at first second h i
  obtain ⟨a,b,_⟩ := BookClaimHistoryBalance.complete k z s (some false) (some false) pos le
  change x.remaining _ _ _ = _ ∧ x.remaining _ _ _ = _
  unfold Book.remaining at a b ⊢
  rw [f,g,h.trans first.symm,i.trans second.symm]
  exact ⟨a,b⟩

theorem verifiedPost (pos : 0 < k) (le : z ≤ 29*k) (nw : 0 < w) (bound : w ≤ k) :
    check k z w (issued k z w s) = true := by
  obtain ⟨a,b⟩ := prior k z w s pos le
  have c := balance12 k z w s pos le bound
  obtain ⟨⟨h,i,_⟩,_,_,d,e,f,g⟩ := joint k z w s (some false) (some false) pos le bound
  unfold afterBook at a b c
  have applies : (issued k z w s).applied "n" = w := by change 0+w = w; omega
  have expected : (issued k z w s).entries = entries z w := by
    rw [entries,if_neg (Nat.ne_of_gt nw)];rfl
  simp only [check,applies,expected,beq_self_eq_true]
  simp only [issued,Setoff.Result.remaining,a,b,c,d,e,f,g,h,i,Except.toOption,beq_self_eq_true]
  rfl

theorem agree (pos : 0 < k) (le : z ≤ 29*k) (a : Reading) :
    agreement k z s (some false) (some false) a := by
  by_cases h : a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity
  · exact BookClaimCreditsAgreement.agree k z s _ _ pos le a h
  have yes : enabled s (some false) (some false) a := by
    simp [enabled,BookClaimSetoffJoint.banned,BookClaimSetoffJoint.unresolved,h]
  have old : BookClaimSetoff.posted s (some false) (some false) a = .ok 1 :=
    (BookClaimSetoffJoint.one ..).mpr (.inr ⟨rfl,yes⟩)
  have run : post (file k z s (some false) (some false)) a = .ok (issued k z k s) :=
    exactResult k z s pos le a yes
  have used : (issued k z k s).applied "n" = k := by change 0+k = k; omega
  unfold agreement readBack
  rw [run,old]
  simp [Except.toOption,used,verifiedPost k z k s pos le pos (Nat.le_refl _)]

end Obligations.Audit.BookClaimSelectionCheck
