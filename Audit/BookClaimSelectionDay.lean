import Audit.BookClaimSelectionPost
namespace Obligations.Audit.BookClaimSelectionDay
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
abbrev afterBook := combined k z w s (some false) (some false)

variable (d : D) (b : Ledger) (key : Key) (rs : List Row) (id : String) (p : Portion)
theorem posted12 (xs : List Row) (out : Hist)
    (found : b.findDuty key = .ok d)
    (complete : d.case.schedule.completeThrough.before (day 12) = false)
    (clean : b.proofs = []) (paid : d.case.schedule.paid = []) (pacts : b.pacts = [])
    (picked : pick b key 12 = rs)
    (clear : fresh rs (offset key id 12 p)) (old : unused d.case id)
    (range : d.range (.part p) = .ok p)
    (start : (day 12).before d.case.schedule.opens = false)
    (order : rs.eraseDups = offset key id 12 p :: xs)
    (path : Path d key rs (init d.case id p) xs out) :
    b.history key (day 12) (day 20) = .ok (BookClaimHistoryRun.finish out 12) := by
  subst rs
  obtain ⟨v,h,rfl⟩ := process d b key _ id p clean paid clear old range start _ xs out order path
  unfold pick at h
  have early : (day 20).before (day 12) = false := rfl
  simp only [Book.history,found,Duty.readHistory,Duty.readRecordedHistory,early,complete,
    Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure,h,pacts]
  rfl

theorem history12 (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    (afterBook k z w s).history main (day 12) (day 20) =
      .ok (plain main (290*k) 10 12 (together k z w)) := by
  have p : pick (l k z s) main 12 = first k z := by
    rw [← (picks k z s (some false) (some false) pos le).1]
    simp only [l,pick,ledger,file,rows,part]
    repeat' first | rfl | split
  have m : pick (afterBook k z w s) main 12 = passive z w :: first k z :=
    congrArg (passive z w :: ·) p
  obtain ⟨u,v,q⟩ := path k z w pos le
  exact posted12 (base k) (afterBook k z w s) main _ tag (leg z w) (first k z)
    (target k z w) rfl rfl rfl rfl rfl m u rfl (range _ _ _ _ _ (by omega) (by omega)) rfl v q

theorem balance12 (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    (afterBook k z w s).remaining main (day 12) (day 20) = .ok (30*k-z-w) := by
  have ok : ∀ e ∈ together k z w, good (plain main (290*k) 10 12 (together k z w)) (day 12) e := by
    simp only [together,first,front]
    split <;> split <;> simp (config := {decide := true}) [plain,BookClaimHistoryRun.finish,
      ends,entered,a,BookClaimHistoryRows.b,c,extra,ending,tag,leg,good,event,item,base,duty,
      Side.reached,ClaimTransfer.Statutory.Evidence.atTime] <;> omega
  have ne : together k z w ≠ [] := by simp [together]
  obtain ⟨v,h,e⟩ := position main (290*k) 10 12 (together k z w) rfl rfl ok ne
    ⟨0,290*k⟩ (Nat.zero_le _) (Nat.le_refl _)
  have found : (afterBook k z w s).findDuty main = .ok (duty main (290*k) 10) := rfl
  have lim : z+w ≤ 290*k := by omega
  rw [(shifted k z w pos le bound ⟨0,290*k⟩ (Nat.zero_le _)).1] at e
  simp only [Book.remaining,found,history12 k z w s pos le bound,whole,h,e,bind,Except.bind,pure,Except.pure]
  simp [window,Nat.min_eq_right lim]
  omega

end Obligations.Audit.BookClaimSelectionDay
