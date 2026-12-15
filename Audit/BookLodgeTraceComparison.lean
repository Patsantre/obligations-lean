import Audit.BookLodgeTraceConsequences
namespace Obligations.Audit.BookLodgeTrace
open Deposit BookLodging
variable {v : Venue} {day : Nat}

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => groupBlock groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)



def sameResult (f : BookLodgeTrace.File) :=
  ∃ q, calculate f = some q ∧ q.lastDay ≤ f.asOf ∧
    q.credited f.asOf = (y .deposit).credited ∧
    q.incomePaidTo f.asOf f.yield .sarbashProposal = (y .deposit).income

def collection (f : BookLodgeTrace.File) :=
  good f .collected ∧ f.principal = 10 ∧ f.yield = 2

theorem collection_iff (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y)
    (f : BookLodgeTrace.File) : sameResult y f ↔ collection f := by
  obtain ⟨_,_,a,_⟩ := shares_test y h
  have b : (y .deposit).income = some (.creditor,2) := (readings _ y h).1
  unfold sameResult collection
  rw [a,b,← valid_iff]
  constructor
  · rintro ⟨q,m,l,c,i⟩
    obtain ⟨x,z,_⟩ := effects f q m l
    rw [x] at c
    rw [z] at i
    cases p : state q <;> simp [p,income] at i
    exact ⟨⟨q,m,p,l⟩,by simpa [p,credited] using c,i⟩
  rintro ⟨⟨q,m,p,l⟩,c,i⟩
  obtain ⟨x,z,_⟩ := effects f q m l
  exact ⟨q,m,l,by simp [x,p,credited,c],by rw [z,p,i]; rfl⟩

end Obligations.Audit.BookLodgeTrace
