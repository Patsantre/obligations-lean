import Audit.BookPactRegisterComplete
import Audit.BookCostRegisterBill
namespace Obligations.Audit.BookCostRegister
open BookFill BookFill.ChargeTests BookChoiceGroups Consistency Composition BookReadings
local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def fee (x : bundle.values) : PerformanceCostConsistency.Outcome := x (.inr .fee)
def separate (x : bundle.values) :=
  (fee x).debit = 150 + (fee x).fee ∧ (fee x).result.remaining.principal = 2000 ∧
  (view x .expense).additionalCost = 11

theorem receipt (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) :
    separate x ∧ (fee x).fee = 9 := by
  have sol : Block.solved T sarbash (tillBlock counter) (tillSource counter)
      (fun i => x (.inr i)) := fun i => h (.inr i)
  obtain ⟨_,_,_,_,debit,left,_⟩ := counter_test _ sol
  have f : (fee x).fee = 9 := Eq.symm ((h (.inr .fee)).2 () PerformanceCostConsistency.Claim.fee (9 : Nat) rfl)
  have k := BookRemedyRegister.sameData false false false false .simultaneous 0 [] _
    (recover ns x h []) (by decide) (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,loss,_⟩ := k
  exact ⟨⟨by rw [f]; exact debit,left,loss⟩,f⟩

def report (detail : Bool) (p : Prices) (v : Version) (x : bundle.values) (r : Report) :=
  separate x ∧ ∃ o, BookTerms.consistent v o ∧ r = record detail p (fee x).fee o

def result (detail : Bool) (p : Prices) (v : Version) := record detail p 9 (chosen v)

theorem reportExact (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) (detail : Bool) (p : Prices) (v : Version) (r : Report) :
    report detail p v x r ↔ clean v items = true ∧ r = result detail p v := by
  obtain ⟨s,e⟩ := receipt ns x h
  simp only [report,s,true_and,resolution v items covers,e,result]
  constructor
  · rintro ⟨o,⟨u,rfl⟩,rfl⟩
    exact ⟨u,rfl⟩
  exact fun ⟨u,b⟩ => ⟨_,⟨u,rfl⟩,b⟩

end Obligations.Audit.BookCostRegister
