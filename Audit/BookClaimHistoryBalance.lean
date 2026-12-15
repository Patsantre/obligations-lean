import Audit.BookClaimHistoryCover
namespace Obligations.Audit.BookClaimHistoryBalance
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
variable (k z : Nat) (s : Timing) (law pact : Option Bool)

theorem byTwelve (pos : 0 < k) (le : z ≤ 29*k) :
    snapshot (ledger k z s law pact) main (base k) 12 (first k z) := by
  have p : pick (ledger k z s law pact) main 12 = first k z := by
    rw [← (picks k z s law pact pos le).1]
    simp only [pick,ledger,file,rows,part]
    repeat' first | rfl | split
  exact history (base k) _ _ _ _ _ rfl rfl rfl rfl rfl rfl p (paths k z pos le).1

def statement (k z : Nat) (l : Ledger) :=
  l.remaining main (day 11) (day 20) = .ok (261*k) ∧
  l.remaining price (day 11) (day 20) = .ok (90*k) ∧
  l.remaining main (day 12) (day 20) = .ok (30*k-z) ∧
  l.remaining main (day 20) (day 20) = .ok (30*k-z) ∧
  l.remaining main (day 20) (day 20) (.part ⟨0,30*k⟩) = .ok (30*k-z) ∧
  l.remaining main (day 20) (day 20) (.part ⟨30*k,290*k⟩) = .ok 0 ∧
  l.remaining price (day 20) (day 20) = .ok 0

theorem complete (pos : 0 < k) (le : z ≤ 29*k) :
    statement k z (ledger k z s law pact) := by
  obtain ⟨m,p,i,j,_⟩ := BookClaimHistoryRead.read k z s law pact pos le
  obtain ⟨a,b,c⟩ := mainOk k z pos le
  obtain ⟨x,y⟩ := priceOk k pos
  obtain ⟨x',y'⟩ := saleAmount k pos
  have mainFound : (ledger k z s law pact).findDuty main = .ok (base k) := rfl
  have saleFound : (ledger k z s law pact).findDuty price = .ok (sale k) := rfl
  have small : 30*k ≤ 290*k := by omega
  have full := original k z pos le ⟨0,290*k⟩ (Nat.zero_le _)
  have low := (original k z pos le ⟨0,30*k⟩ (Nat.zero_le _)).1
  have high := (original k z pos le ⟨30*k,290*k⟩ small).1
  unfold base at full low high
  unfold sale at x' y'
  unfold statement
  rw [readAt _ _ _ _ _ _ mainFound i rfl rfl c _ ⟨0,290*k⟩ (Nat.zero_le _) (Nat.le_refl _) (whole ..),
    readAt _ _ _ _ _ _ saleFound j rfl rfl y _ ⟨0,100*k⟩ (Nat.zero_le _) (Nat.le_refl _) (whole ..),
    readAt _ _ _ _ _ _ mainFound (byTwelve k z s law pact pos le) rfl rfl b _ ⟨0,290*k⟩ (Nat.zero_le _) (Nat.le_refl _) (whole ..),
    readAt _ _ _ _ _ _ mainFound m rfl rfl a _ ⟨0,290*k⟩ (Nat.zero_le _) (Nat.le_refl _) (whole ..),
    readAt _ _ _ _ _ _ mainFound m rfl rfl a (.part ⟨0,30*k⟩) ⟨0,30*k⟩ (Nat.zero_le _) small (range _ _ _ _ _ (Nat.zero_le _) small),
    readAt _ _ _ _ _ _ mainFound m rfl rfl a (.part ⟨30*k,290*k⟩) ⟨30*k,290*k⟩ small (Nat.le_refl _) (range _ _ _ _ _ small (Nat.le_refl _)),
    readAt _ _ _ _ _ _ saleFound p rfl rfl x _ ⟨0,100*k⟩ (Nat.zero_le _) (Nat.le_refl _) (whole ..),
    full.2,full.1,low,high,x',y']
  simp only [window,Except.ok.injEq]
  clear full low high
  have h : z ≤ 30*k := by omega
  have g : 59*k-z ≤ 290*k := by omega
  simp [Nat.min_eq_right h,Nat.min_eq_right (Nat.le_trans h small),
    Nat.min_eq_left small,Nat.min_eq_right g]
  repeat' constructor <;> omega

end Obligations.Audit.BookClaimHistoryBalance
