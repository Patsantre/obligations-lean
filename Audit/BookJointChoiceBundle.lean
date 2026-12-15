import Audit.BookJointChoiceElection
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {P D H : Type}
variable (base : Content (BookText.Event P D) → Prop) (facts : H → P → D → Situation → Prop)
  (cases : J → Docket P (BookText.Event P D))

def joined : Subtype (combined base facts) ⊕ J → List (Content (BookText.Event P D))
  | .inl c => [c.val]
  | .inr j => (cases j).row

def together :=
  ∃ seen, satisfies (combined base facts) seen ∧ ∀ j, (cases j).fulfilled seen

theorem singleSeen (seen : (BookText.Event P D) → Prop) :
    (∀ i, covers seen (joined base facts cases i)) ↔
      satisfies (combined base facts) seen ∧ ∀ j, (cases j).fulfilled seen := by
  constructor
  · intro h
    refine ⟨fun c m => ?_,fun j => (meaning _ _).mp (h (.inr j))⟩
    simpa [covers,joined] using h (.inl ⟨c,m⟩)
  rintro ⟨all,alt⟩ (⟨c,h⟩|j)
  · exact ⟨c,by simp [joined],all _ h⟩
  exact (meaning _ _).mpr (alt j)

variable [DecidableEq P] [DecidableEq D]
theorem finiteEvidence :
    together base facts cases ↔
      ∀ js, solve (List.map (joined base facts cases) js) ≠ [] := by
  rw [← finite]
  exact exists_congr fun seen => (singleSeen base facts cases seen).symm

theorem obstruction :
    ¬ together base facts cases ↔
      ∃ js, solve (List.map (joined base facts cases) js) = [] := by
  rw [finiteEvidence]
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    exact no (fun js sol => bad ⟨js,sol⟩)
  rintro ⟨js,h⟩ all
  exact all js h

end Obligations.Audit.BookJointChoice
