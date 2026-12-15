import Audit.BookJointChoicePlan
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open ChoiceOfPerformance
abbrev Action := BookText.Event Nat Nat

def warningAt (site : Nat) := task 1 site .unsuitableCrane
def silenceAt (site : Nat) := flip (warningAt site)
def options := [silenceAt 7,silenceAt 8]

def file (who : Holder) (cut : Nat) (events : List (ChoiceTiming.Event (Content Action))) :
    Docket Nat Action :=
  { duty := ⟨1,2,⟨fun x => x ∈ options,
      ⟨silenceAt 7,silenceAt 8,by decide,by decide,by decide⟩,who⟩⟩
    options := options
    full := fun _ => Iff.rfl
    decide := fun x => inferInstanceAs (Decidable (x ∈ options))
    limit := .prescribed (.fixed ⟨4,4,by decide⟩)
    calendar := {}, formed := 1, cut, history := events }

def pending := (file .debtor 4 []).row
def left := [warningAt 7]
def right := [warningAt 8]
def notice (h : Holder) (day site : Nat) : ChoiceTiming.Event (Content Action) :=
  ⟨.notice h (.received day),silenceAt site⟩

theorem triple :
    solve [left,right] ≠ [] ∧ solve [left,pending] ≠ [] ∧ solve [right,pending] ≠ [] ∧
    ¬ ∃ seen, ∀ row ∈ [left,right,pending], covers seen row := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rw [← successful]
  exact fun h => h rfl

theorem deadline :
    (file .debtor 4 [notice .creditor 4 7]).row = options ∧
    (file .debtor 5 [notice .creditor 5 7]).row = [silenceAt 7] ∧
    solve [left,(file .debtor 5 [notice .creditor 5 7]).row] = [] ∧
    solve [left,(file .debtor 5 [notice .debtor 4 8,notice .creditor 5 7]).row] ≠ [] :=
  ⟨rfl,rfl,rfl,by decide⟩

end Obligations.Audit.BookJointChoice
