import Audit.BookClaimConcurrentPayment
namespace Obligations.Audit.BookClaimConcurrentBalance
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

theorem atClose (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k)
    (ext : Extent) (p : Portion) (ord : p.lo ≤ p.hi) (hi : p.hi ≤ 290*k)
    (rng : (base k).range ext = .ok p) :
    (combined k z w s law pact).remaining main (day 20) (day 20) ext =
      .ok (window p (z+w) (30*k) (290*k)) := by
  have found : (combined k z w s law pact).findDuty main = .ok (base k) := rfl
  have hist := (histories k z w s law pact pos le bound).1
  have ok := (verified k z w pos le bound).2.1
  have all : prior .atEvent (day 20) (together k z w) = together k z w := by
    simp only [together,first,front]
    split <;> split <;> rfl
  obtain ⟨v,h,e⟩ := atTime main (290*k) 10 20 .atEvent (together k z w) _
    rfl rfl (ok _ _) all p ord hi
  change (target k z w).position p (day 20) (day 20) = .ok v at h
  simp only [Book.remaining,found,hist,rng,h,bind,Except.bind,pure,Except.pure,e,
    (shifted k z w pos le bound p ord).1]

def counter := duty reverseKey k (basisDay s)
def reverseEnd := ending (counter k s).case tag 12 (leg 0 w)

theorem reverse (bound : w ≤ k) :
    (combined k z w s law pact).remaining reverseKey (day 20) (day 20) = .ok (k-w) := by
  let l := combined k z w s law pact
  have found : l.findDuty reverseKey = .ok (counter k s) := rfl
  have pickRow : pick l reverseKey 20 = [active w] := by
    simp only [l,combined,pick,ledger,file,rows,part]
    repeat' first | rfl | split
  have hist := posted (counter k s) l reverseKey [active w] tag (leg 0 w) []
    (init (counter k s).case tag (leg 0 w)) found rfl rfl rfl rfl pickRow
    (by simp [fresh,active]) rfl (range _ _ _ _ _ (Nat.zero_le _) (by omega))
    (by cases s <;> rfl) rfl (.nil _)
  have ok : ∀ e ∈ [reverseEnd k w s], ready
      (plain reverseKey k (basisDay s) 20 [reverseEnd k w s]) .atEvent (day 20) e := by
    simp (config := {decide := true}) [ready,plain,finish,reverseEnd,counter,duty,ending,leg,
      ClaimTransfer.Statutory.Evidence.atTime,bound]
  obtain ⟨v,h,e⟩ := atTime reverseKey k (basisDay s) 20 .atEvent [reverseEnd k w s]
    [reverseEnd k w s] (by cases s <;> rfl) rfl ok rfl ⟨0,k⟩ (Nat.zero_le _) (Nat.le_refl _)
  change (finish (init (counter k s).case tag (leg 0 w)) 20).position ⟨0,k⟩ (day 20) (day 20) = .ok v at h
  have rng : (counter k s).range .whole = .ok ⟨0,k⟩ := whole ..
  change l.remaining _ _ _ = _
  simp only [Book.remaining,found,hist,rng,h,bind,Except.bind,pure,Except.pure,e]
  rw [pair ⟨0,k⟩ (Nat.zero_le _) _ 0 0 w (Nat.zero_le _) (by
    intro i; simp [reverseEnd,ending,leg,Portion.has])]
  simp [window,Nat.min_eq_right bound]

end Obligations.Audit.BookClaimConcurrentBalance
