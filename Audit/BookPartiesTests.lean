import Audit.BookPartiesTable
import Audit.BookPartiesBenefits
import Audit.BookFillPluralTests
namespace Obligations.Audit.BookParties

open BookFill BookFill.ChargeTests BookReadings Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def stranger : PersonalDefenceConsistency.Claim String Nat := ⟨"К","посторонний",.perform 10⟩

/-- Воспроизведение прежнего входа на существующем примере второго заказа. -/
def beforeFix : Assessment (PersonalDefenceConsistency.History String Nat) Unit :=
  ⟨{personalData groupCase with facts := partiesFacts},⟨4,0⟩,⟨4,0⟩,()⟩

theorem old_positive :
    ∃ out, Witness (PersonalDefenceConsistency.model String Nat) beforeFix out ∧ out stranger := by
  obtain ⟨out,h⟩ := PersonalDefenceConsistency.personalDefence_realizable String Nat beforeFix rfl
  refine ⟨out,h,(h.1 stranger).mpr ⟨⟨rfl,rfl,rfl⟩,?_⟩⟩
  exact ⟨trivial,fun h => h.2⟩

theorem outside_case : ¬ member groupCase stranger.respondent := by
  rintro ⟨i,e⟩
  change (if i = 0 then "Д" else "содолжник") = "посторонний" at e
  split at e
  · exact (by decide : "Д" ≠ "посторонний") e
  · exact (by decide : "содолжник" ≠ "посторонний") e

local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "J" => groupBlock groupCase

theorem corrected (r : Profile) :
    ∃ y : Block.values J, Block.solved T r J (groupSource groupCase) y ∧
      sharedBalance groupCase y ∧
      ¬ y .personal stranger ∧ y .personal (memberClaim groupCase 0) ∧
      ¬ y .personal (memberClaim groupCase 1) := by
  obtain ⟨y,h,bal,_⟩ := closed_group_exists groupCase T r
  refine ⟨y,h,bal,no_outsider _ _ _ _ h _ outside_case,?_,?_⟩
  · exact (personal_exact _ _ _ _ h _).mpr ⟨0,rfl,trivial,fun k => k.2⟩
  intro pass
  have yes := ((matches_after_checks _ _ _ _ h _).mp pass).2
  exact yes.2 ⟨trivial,trivial⟩

theorem unchanged_joint (y : Block.values J) (h : Block.solved T sarbash J (groupSource groupCase) y) :
    ¬ y .personal stranger ∧ (y .joint).passes 0 10 ∧ ¬ (y .joint).passes 1 10 ∧
    (y .deposit).credited = 10 ∧ (y .recourse).externalBalance = 0 := by
  obtain ⟨_,_,credited,zero,_,first,second⟩ := shares_test y h
  exact ⟨no_outsider _ _ _ _ h _ outside_case,first,second,credited,zero⟩

end Obligations.Audit.BookParties
