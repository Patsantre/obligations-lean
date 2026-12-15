import Audit.BookClaimConcurrentBalance
namespace Obligations.Audit.BookClaimConcurrentJoint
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

open BookClaimConcurrentBalance BookClaimCreditsParts BookClaimCreditsFull

def outcome (l : Ledger) (k z w : Nat) :=
  paid l k z ∧ settled l ∧
  l.remaining main (day 20) (day 20) = .ok (30*k-z-w) ∧
  l.remaining main (day 20) (day 20) (.part ⟨0,30*k⟩) = .ok (30*k-z-w) ∧
  l.remaining main (day 20) (day 20) (.part ⟨30*k,290*k⟩) = .ok 0 ∧
  l.remaining price (day 20) (day 20) = .ok 0 ∧
  l.remaining reverseKey (day 20) (day 20) = .ok (k-w)

theorem joint (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    outcome (combined k z w s law pact) k z w := by
  have small : 30*k ≤ 290*k := by omega
  have u : z+w ≤ 30*k := by omega
  have mainEq := same k z w s law pact pos le bound .whole ⟨0,290*k⟩
    (Nat.zero_le _) (Nat.le_refl _) (whole ..)
  have priceEq := priceSame k z w s law pact pos le bound
  have m : (combined k z w s law pact).findDuty main = (ledger k z s law pact).findDuty main := rfl
  have p : (combined k z w s law pact).findDuty price = (ledger k z s law pact).findDuty price := rfl
  have post := atClose k z w s law pact pos le bound
  refine ⟨?_,?_,?_,?_,?_,?_,BookClaimConcurrentBalance.reverse k z w s law pact bound⟩
  · unfold paid
    rw [mainEq,priceEq,
      same k z w s law pact pos le bound (.part ⟨0,30*k⟩) ⟨0,30*k⟩ (Nat.zero_le _) small
        (range _ _ _ _ _ (Nat.zero_le _) small),
      same k z w s law pact pos le bound (.part ⟨30*k,290*k⟩) ⟨30*k,290*k⟩ small (Nat.le_refl _)
        (range _ _ _ _ _ small (Nat.le_refl _))]
    exact exactCredits k z s law pact pos le
  · have old := BookClaimCreditsFull.dates k z s law pact pos le
    unfold settled Forgiveness.fullPayment at old ⊢
    rw [mainEq,priceEq,m,p]
    exact old
  · rw [post .whole ⟨0,290*k⟩ (Nat.zero_le _) (Nat.le_refl _) (whole ..)]
    simp [window,Nat.min_eq_right (Nat.le_trans u small)]
    omega
  · rw [post (.part ⟨0,30*k⟩) ⟨0,30*k⟩ (Nat.zero_le _) small (range _ _ _ _ _ (Nat.zero_le _) small)]
    simp [window,Nat.min_eq_right u,Nat.min_eq_left small]
    omega
  · rw [post (.part ⟨30*k,290*k⟩) ⟨30*k,290*k⟩ small (Nat.le_refl _) (range _ _ _ _ _ small (Nat.le_refl _))]
    simp [window,Nat.min_eq_right (Nat.le_trans u small),Nat.sub_eq_zero_of_le u]
  · have old := (BookClaimHistoryBalance.complete k z s law pact pos le).2.2.2.2.2.2
    have a := (histories k z w s law pact pos le bound).2
    have b := (BookClaimHistoryRead.read k z s law pact pos le).2.1
    unfold snapshot at a b
    unfold Book.remaining at old ⊢
    rw [p,a.trans b.symm]
    exact old

theorem closure (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    (combined k z w s law pact).remaining main (day 20) (day 20) = .ok 0 ↔
      z = 29*k ∧ w = k := by
  rw [(joint k z w s law pact pos le bound).2.2.1,Except.ok.injEq]
  omega

end Obligations.Audit.BookClaimConcurrentJoint
