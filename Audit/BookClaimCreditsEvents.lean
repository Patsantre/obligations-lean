import Audit.BookClaimCreditsDates
namespace Obligations.Audit.BookClaimCreditsEvents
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

def stages (h : Hist) (early : List Event) :=
  regular h ∧ (∀ s t, ∀ e ∈ h.ends, ready h s t e) ∧
  prior .beforeEvent (day 11) h.ends = [] ∧
  prior .atEvent (day 11) h.ends = early ∧
  prior .beforeEvent (day 12) h.ends = early ∧
  prior .atEvent (day 12) h.ends = h.ends

abbrev book (d : D) (rs : List Row) := finish (entered d rs) 20

macro "checkStages" : tactic => `(tactic|
  (refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
   intro side t
   simp (config := {decide := true}) [book,finish,entered,second,f,g,a,b,c,ready,event,item,
     base,sale,duty,ClaimTransfer.Statutory.Evidence.atTime] <;> omega))

theorem priceStages (k : Nat) (pos : 0 < k) :
    stages (book (sale k) (second k)) (ends (sale k) [f k]) := by
  checkStages

theorem mainStages (k z : Nat) (pos : 0 < k) (le : z ≤ 29*k) :
    stages (book (base k) (first k z)) (ends (base k) (front k z)) := by
  simp only [first,front]
  split <;> split <;> first | omega | checkStages

end Obligations.Audit.BookClaimCreditsEvents
