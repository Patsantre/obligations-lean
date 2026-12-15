import Audit.BookClaimHistoryPosition
namespace Obligations.Audit.BookClaimHistoryCalc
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

def ends (d : D) (xs : List Row) := (entered d xs).ends

def valid (key : Key) (n start cut : Nat) (xs : List Row) :=
  let es := ends (duty key n start) xs
  es ≠ [] ∧ ∀ e ∈ es, good (plain key n start cut es) (day cut) e

theorem readAt (l : Ledger) (key : Key) (n start cut : Nat) (xs : List Row)
    (found : l.findDuty key = .ok (duty key n start))
    (hist : snapshot l key (duty key n start) cut xs)
    (opened : Side.atEvent.reached (day cut) (day start) = true)
    (seen : (day 20).before (day cut) = false)
    (ok : valid key n start cut xs)
    (extent : Extent) (p : Portion) (lo : p.lo ≤ p.hi) (hi : p.hi ≤ n)
    (range : (duty key n start).range extent = .ok p) :
    l.remaining key (day cut) (day 20) extent = .ok (left p (ends (duty key n start) xs)) := by
  unfold snapshot at hist
  obtain ⟨v,h,eq⟩ := position key n start cut _ opened seen ok.2 ok.1 p lo hi
  rw [← eq]
  change (finish (entered (duty key n start) xs) cut).position p (day cut) (day 20) = .ok v at h
  simp only [Book.remaining,found,hist,range,h,bind,Except.bind,pure,Except.pure]

theorem whole (key : Key) (n start : Nat) :
    (duty key n start).range .whole = .ok ⟨0,n⟩ := by
  simp [Duty.range,duty,Delay.Case.whole]

variable (k z : Nat)
macro "verifyEvents" : tactic => `(tactic|
  (simp (config := {decide := true}) [valid,ends,entered,second,f,g,a,b,c,good,plain,finish,event,item,
    duty,Side.reached,ClaimTransfer.Statutory.Evidence.atTime] <;> omega))

theorem priceOk (pos : 0 < k) :
    valid price (100*k) 7 20 (second k) ∧ valid price (100*k) 7 11 [f k] := by
  constructor <;> verifyEvents

theorem mainOk (pos : 0 < k) (le : z ≤ 29*k) :
    valid main (290*k) 10 20 (first k z) ∧ valid main (290*k) 10 12 (first k z) ∧
    valid main (290*k) 10 11 (front k z) := by
  simp only [first,front]
  split <;> split <;> first | omega | verifyEvents

end Obligations.Audit.BookClaimHistoryCalc
