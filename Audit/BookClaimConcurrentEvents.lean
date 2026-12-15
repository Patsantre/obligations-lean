import Audit.BookClaimConcurrentCalendar
namespace Obligations.Audit.BookClaimConcurrentEvents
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

def early := ends (base k) (front k z)
def paidOnly := ends (base k) (first k z)
def offsetOnly := early k z ++ [extra k z w]
def clean (h : Hist) := ∀ s t, ∀ e ∈ h.ends, ready h s t e

def valid (h : Hist) (front paid rest : List Event) :=
  concurrent h ∧ clean h ∧ clean (other h) ∧
  prior .beforeEvent (day 11) h.ends = [] ∧
  prior .atEvent (day 11) h.ends = front ∧
  prior .beforeEvent (day 12) h.ends = front ∧
  prior .atEvent (day 12) h.ends = h.ends ∧
  (cash h).ends = paid ∧ (other h).ends = rest ∧
  prior .atEvent (day 12) (other h).ends = rest

theorem verified (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    valid (target k z w) (early k z) (paidOnly k z) (offsetOnly k z w) := by
  simp only [target,together,offsetOnly,early,paidOnly,first,front]
  split <;> split
  all_goals first | omega | skip
  all_goals refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals intro side t
  all_goals simp (config := {decide := true}) [other,plain,finish,ends,entered,a,b,c,
    extra,ending,tag,leg,ready,event,item,base,duty,ClaimTransfer.Statutory.Evidence.atTime] <;> omega

theorem shifted (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k)
    (p : Portion) (ord : p.lo ≤ p.hi) :
    left p (together k z w) = window p (z+w) (30*k) (290*k) ∧
    left p (offsetOnly k z w) = window p (z+w) (30*k) (59*k-z) := by
  simp only [together,offsetOnly,early,first,front]
  split <;> split <;> constructor <;> apply pair p ord <;> first | omega | skip
  all_goals intro i
  all_goals simp [ends,entered,a,b,c,event,item,extra,leg,ending,Portion.has] <;> omega

end Obligations.Audit.BookClaimConcurrentEvents
