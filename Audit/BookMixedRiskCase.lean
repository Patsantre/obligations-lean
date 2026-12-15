import Audit.BookMixedRiskRule
namespace Obligations.Audit.BookMixedRisk
open Damages CreditorConduct Responsibility
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def t (n : Nat) : Moment := ⟨n,0⟩
def yes := Evidence.decided true (t 3)
def no := Evidence.decided false (t 3)
def event : Ref Nat Nat := ⟨1,2,3,4,5,t 2⟩

def assess (business careful : Bool) : Case Nat Nat :=
  ⟨event,fun _ => {wrongful := yes,inBusiness := if business then yes else no,
                   care := if careful then ⟨yes,yes⟩ else ⟨no,no⟩},some (t 4)⟩

def review (why : Reason) (base left : Nat) : Review Nat Nat :=
  {ref := event,id := 6,currency := 7,target := .allDamages,throughTime := t 3,
   evidenceClosed := some (t 4),reasons := [why],order := some ⟨base,left,t 5⟩}

def file (why : Reason) (base left paid : Nat) : File Nat Nat :=
  {ref := event,market := {place := 8,currency := 7},completeThrough := t 7,
   heads := [⟨9,t 2,yes,.actual (.established base (t 3))⟩],
   receipts := [⟨event,10,7,t 6,t 6,.paidDamages,paid⟩],
   creditorConduct := [review why base left]}

def award (b c : Bool) (why : Reason) (base left paid : Nat) :=
  (assess b c).award (file why base left paid) (some event) (t 7) (t 7) Prod.mk

theorem sameReduction (why : Reason) (base left paid : Nat) :
    (assess false false).decide (t 2) (t 7) = .culpable ∧
    (assess true true).decide (t 2) (t 7) = .businessRisk ∧
    award false false why base left paid = award true true why base left paid ∧
    award false true why base left paid = .ok {} := by
  refine ⟨rfl,rfl,?_,rfl⟩
  exact uncapped _ _ (file why base left paid) (t 7) (t 7) Prod.mk rfl rfl rfl rfl rfl rfl

end Obligations.Audit.BookMixedRisk
