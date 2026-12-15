import Audit.BookClaimCreditsAgreement
import Obligations.Forgiveness
namespace Obligations.Audit.BookClaimCreditsFull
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
open BookClaimCreditsParts BookClaimBookCheck BookClaimBookDates
open BookClaimHistoryBalance BookClaimHistoryCounter

open Forgiveness (fullPayment)

def settled (l : Ledger) :=
  fullPayment l main (day 20) (day 20) = .ok none ∧
  fullPayment l price (day 20) (day 20) = .ok (some (day 12))

theorem dates (pos : 0 < k) (le : z ≤ 29*k) :
    settled (ledger k z s law pact) := by
  obtain ⟨a,b,_⟩ := exactCredits k z s law pact pos le
  have m : (ledger k z s law pact).findDuty main = .ok (base k) := rfl
  have p : (ledger k z s law pact).findDuty price = .ok (sale k) := rfl
  have x : (29*k+(231*k+z) != 290*k) = true := by simp; omega
  have y : (10*k+90*k != 100*k) = false := by simp; omega
  have t : (100*k == 0) = false := by simp; omega
  have u : (base k).case.schedule.units = 290*k := rfl
  have v : (sale k).case.schedule.units = 100*k := rfl
  simp only [settled,fullPayment,m,p,a,b,bind,Except.bind,pure,Except.pure,List.foldl,
    Nat.zero_add,u,v,x,y,t,Bool.or_true,Bool.false_or,if_true,Bool.false_eq_true,if_false]
  constructor <;> first | trivial | rfl

def reconcileAmounts (k z spare : Nat) :=
  29*k+10*k = k*r.money.amount ∧
  (231*k+z)+90*k+spare = k*u.money.amount ∧
  (29*k+(231*k+z))+spare = 290*k ∧
  10*k+90*k = 100*k ∧ 0 < spare

theorem funds (t : Trial data) (l : Setoff.Result String) :
    reconcileAmounts t.k t.z (BookClaimBookModel.value (t,l) .spare) := by
  have eq : BookClaimBookModel.value (t,l) .spare = 30*t.k-t.z := by
    change (BookClaimJournal.sums t.ys).spare = _
    rw [BookClaimBookParts.exactLine];rfl
  have le := (balances t).2.2.2
  have pos := t.pos
  rw [eq,reconcileAmounts,show r.money.amount = 39 from rfl,show u.money.amount = 351 from rfl]
  omega

end Obligations.Audit.BookClaimCreditsFull
