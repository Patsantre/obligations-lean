import Audit.BookForfeitCourt
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def oneLeft : Ruling :=
  ⟨{raised with file := {raised.file with entries := []}},⟨1,none⟩,5,29,
    some ⟨true,1⟩,1,ordinary ⟨false,false,true,false,false⟩,0,.bookGap,0,0,1⟩

theorem unit_after_creditor :
    decideAmount (amount oneLeft) oneLeft.contribution oneLeft.facts (some 1) =
      .error .minimumUnitUnresolved ∧
    decideAmount (amount oneLeft) oneLeft.contribution oneLeft.facts (some 1) 0 .keepMinimum =
      .ok ⟨29,1,1⟩ ∧
    matchesClaim (withFinal oneLeft) := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem still_open : ¬ exactRange oneLeft := by
  intro h
  exact h.2.2.1 (Or.inr ⟨rfl,rfl,rfl,rfl⟩)

theorem separate_reading : exactRange {oneLeft with unit := .keepMinimum} := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,by decide,rfl⟩,?_,by decide,by decide⟩
  simp [blocked,oneLeft,ordinary,Findings.review,Motion.timely]

theorem loss_covers :
    (∀ n, permits 100 0 .mayReduce .bookGap n → max n 100 - 30 = 70) ∧
    (Decision.mk 100 100 60).compensation .offset 100 = ⟨60,40⟩ := by
  refine ⟨?_,rfl⟩
  intro n h
  simp [permits] at h
  omega

end Obligations.Audit.BookForfeit
