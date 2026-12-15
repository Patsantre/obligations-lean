import Audit.BookClaimCreditsRead
namespace Obligations.Audit.BookClaimCreditsParts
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
variable (k z : Nat) (s : Timing) (law pact : Option Bool)

def paid (l : Ledger) (k z : Nat) :=
  l.performanceCredits main .whole (day 20) (day 20) =
    .ok [⟨day 11,29*k⟩,⟨day 12,231*k+z⟩] ∧
  l.performanceCredits price .whole (day 20) (day 20) =
    .ok [⟨day 11,10*k⟩,⟨day 12,90*k⟩] ∧
  l.performanceCredits main (.part ⟨0,30*k⟩) (day 20) (day 20) = .ok (line 11 z) ∧
  l.performanceCredits main (.part ⟨30*k,290*k⟩) (day 20) (day 20) =
    .ok (line 11 (29*k-z) ++ [⟨day 12,231*k+z⟩])

theorem exactCredits (pos : 0 < k) (le : z ≤ 29*k) :
    paid (ledger k z s law pact) k z := by
  have small : 30*k ≤ 290*k := by omega
  have h : z ≤ 30*k := by omega
  have g : 59*k-z ≤ 290*k := by omega
  have f : 30*k ≤ 59*k-z := by omega
  have a := portion k z s law pact pos le
  refine ⟨?_,saleLines k z s law pact pos le,?_,?_⟩
  · rw [a .whole ⟨0,290*k⟩ (Nat.zero_le _) (Nat.le_refl _) (whole ..)]
    have x : 290*k-(290*k-(z+(59*k-z-30*k))) = 29*k := by omega
    have y : 290*k-(z+(59*k-z-30*k))-(290*k-(z+(290*k-30*k))) = 231*k+z := by omega
    have p : 0 < 29*k := by omega
    have q : 0 < 231*k+z := by omega
    simp [window,Nat.min_eq_right (Nat.le_trans h small),Nat.min_eq_right g,x,y,line,p,q]
  · rw [a (.part ⟨0,30*k⟩) ⟨0,30*k⟩ (Nat.zero_le _) small (range _ _ _ _ _ (Nat.zero_le _) small)]
    have x : 30*k-(30*k-z) = z := by omega
    simp [window,Nat.min_eq_right h,Nat.min_eq_left f,Nat.min_eq_left small,x,line]
  · rw [a (.part ⟨30*k,290*k⟩) ⟨30*k,290*k⟩ small (Nat.le_refl _) (range _ _ _ _ _ small (Nat.le_refl _))]
    have x : 290*k-30*k-(231*k+z) = 29*k-z := by omega
    have y : 290*k-30*k-(59*k-z-30*k) = 231*k+z := by omega
    have q : 0 < 231*k+z := by omega
    simp [window,Nat.min_eq_right (Nat.le_trans h small),Nat.min_eq_right g,
      Nat.sub_eq_zero_of_le h,x,y,line,q]

end Obligations.Audit.BookClaimCreditsParts
