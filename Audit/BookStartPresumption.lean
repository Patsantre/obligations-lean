import Audit.BookStartTender
import Audit.BookSlotTests
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency Composition

inductive Terms where
  | oneWithRemedies
  | severalUnresolved
  | confirmedAlternative
  | confirmedFacultative
  deriving DecidableEq

def classify : Terms → ContractReading
  | .severalUnresolved | .confirmedAlternative => .severalPerformances
  | .confirmedFacultative => .principalWithSubstitute
  | .oneWithRemedies => .onePerformanceWithRemedies

variable {P : Type} (f : BookElection.File P)
open BookElection

def claim (q : Terms) := MayDemandAfterInaction (pair f) (classify q) (limit f)
  (period f) {} f.requested

theorem presumption (q : Terms) (p : Content Act) :
    claim f q p ↔ p = (pair f).main ∨
      (q = .severalUnresolved ∨ q = .confirmedAlternative) ∧ p = (pair f).substitute := by
  obtain ⟨single,both,_⟩ := (BookElection.compare f).2 p
  cases q
  · simp [claim,classify,MayDemandAfterInaction,late f]
  · simpa [claim,classify] using both
  · simpa [claim,classify] using both
  simpa [claim,classify] using single

theorem additional (q : Terms) :
    claim f q (pair f).substitute ↔ q = .severalUnresolved ∨ q = .confirmedAlternative := by
  rw [presumption]
  simp [(pair f).distinct.symm]

theorem same_claims (q r : Terms) :
    (∀ p, claim f q p ↔ claim f r p) ↔
      ((q = .severalUnresolved ∨ q = .confirmedAlternative) ↔
        (r = .severalUnresolved ∨ r = .confirmedAlternative)) := by
  constructor
  · intro h
    rw [← additional f,← additional f]
    exact h _
  intro e p
  rw [presumption,presumption,e]

theorem arbitrary {X : Type} (a : ChoiceOfPerformance.Alternative X)
    (holder : a.holder = .debtor) (p : X) :
    Witness (ChoiceConsistency.alternative X)
      (ElectionDeclaration.assessment a .deadlineMissed .creditorDemands p ⟨0,0⟩ ⟨0,0⟩) (some p) ↔
      a.available p := by
  constructor
  · rintro ⟨⟨h,_⟩ | ⟨_,h⟩,_⟩
    · exact h.1
    contradiction
  intro valid
  have fix := (overdueChoice_iff a .creditorDemands p).mpr
    ⟨by simp [holder,remedyForMissedChoice],valid⟩
  exact (ChoiceCalendarOrder.declaration_exact a ⟨p,0,_,_,fix⟩ _ _ _).mpr rfl

end Obligations.Audit.BookStart
