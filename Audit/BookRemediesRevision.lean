import Audit.BookRemediesBinding
namespace Obligations.Audit.BookRemedies
open ChoiceOfPerformance Consistency Composition

/- С. 31. Отдельная реконструкция изменения уже выбранного предмета.
Флаг effective означает проверку всех прочих условий нового соглашения. -/
variable {P : Type}

structure Revision (P : Type) where
  item : P
  consent : Bool
  effective : Bool

def revise (x : P) (r : Revision P) := if r.consent && r.effective then r.item else x

theorem no_consent (rs : List (Revision P)) (x : P)
    (none : ∀ r ∈ rs, r.consent = false) : rs.foldl revise x = x := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih _ (fun z hz => none z (List.mem_cons.mpr (.inr hz)))]
    simp [revise,none r (by simp)]

theorem change_requires_agreement (rs : List (Revision P)) (x y : P)
    (result : rs.foldl revise x = y) (changed : x ≠ y) :
    ∃ r ∈ rs, r.consent = true ∧ r.effective = true ∧ r.item = y := by
  induction rs generalizing x with
  | nil => exact False.elim (changed result)
  | cons r rs ih =>
    rw [List.foldl_cons] at result
    by_cases e : revise x r = y
    · unfold revise at e
      split at e
      · next h => exact ⟨r,by simp,(Bool.and_eq_true _ _).mp h |>.1,
          (Bool.and_eq_true _ _).mp h |>.2,e⟩
      exact False.elim (changed e)
    obtain ⟨m,mem,h⟩ := ih _ result e
    exact ⟨m,List.mem_cons.mpr (.inr mem),h⟩

end Obligations.Audit.BookRemedies
