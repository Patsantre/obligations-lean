import Audit.BookStartTable
import Audit.BookStartRange
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency Composition

open BookElection
local notation "F" => BookCashElectionTests.file
def run : Course := ⟨5,6,some 6,some 12,by decide,by simp,by simp⟩
def work : SubstituteTender (Content Act) := BookCashElectionTests.completed.tender

theorem in_progress :
    state run .byDeadline 7 = .replacing ∧
    ¬ DemandUnder320_1 (pair F) (stage run .byDeadline 7) (pair F).main ∧
    (datedMain "Д" "К" (pair F) 5 6 (permits run .byDeadline work) .pending work).DueAndOutstanding 7 ∧
    state run .byDeadline 12 = .discharged ∧
    mayTender (pair F) 5 6 false .pending work = false := by
  exact ⟨rfl,(fun h => by cases h.1),⟨by decide,by change 7 < 12; decide⟩,rfl,rfl⟩

def lateRun : Course := ⟨5,6,some 8,some 12,by decide,by simp,by simp⟩

theorem readings :
    state lateRun .byDeadline 7 = .claimMain ∧ state lateRun .lateAllowed 7 = .claimMain ∧
    state lateRun .byDeadline 8 = .claimMain ∧ state lateRun .lateAllowed 8 = .replacing ∧
    state lateRun .byDeadline 12 = .claimMain ∧ state lateRun .lateAllowed 12 = .discharged ∧
    ¬ ∃ x, ∀ r, Witness (model (pair F)) (checkAt lateRun 8 r) x := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [common _ _ _ (by decide)]
  exact fun h => h ⟨8,rfl,by decide,by decide⟩

def uncertain : Evidence := ⟨5,6,⟨6,8,by decide⟩,⟨10,12,by decide⟩,by decide,by decide,by decide⟩

theorem open_range :
    (¬ ∃ o, ∀ c, fits uncertain c → state c .byDeadline 9 = o) ∧
    (∀ c, fits uncertain c → state c .lateAllowed 9 = .replacing) := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨x,y⟩ := (unanimous uncertain .byDeadline 9 (by decide) o).mp h
    exact (by decide : State.replacing ≠ .claimMain) (x.trans y.symm)
  exact (unanimous uncertain .lateAllowed 9 (by decide) _).mpr ⟨rfl,rfl⟩

end Obligations.Audit.BookStart
