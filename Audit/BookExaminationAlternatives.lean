import Audit.BookExaminationJoin
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

def below (x y : Arrival) := join y x = y
def finish (a : Arrival) (xs : List Arrival) := xs.foldl join a

theorem upper (a : Arrival) (xs : List Arrival) (b : Arrival) :
    below (finish a xs) b ↔ below a b ∧ ∀ x ∈ xs, below x b := by
  have two (x y : Arrival) : below (join x y) b ↔ below x b ∧ below y b := by
    unfold below
    constructor
    · intro h
      constructor
      · calc
          join b x = join (join b (join x y)) x := by rw [h]
          _ = b := by rw [assoc,comm (join x y) x,← assoc x,idem,h]
      calc
        join b y = join (join b (join x y)) y := by rw [h]
        _ = b := by rw [assoc,assoc x,idem,h]
    rintro ⟨u,v⟩
    rw [← assoc,u,v]
  induction xs generalizing a with
  | nil => simp [finish]
  | cons x xs ih =>
    change below (finish (join a x) xs) b ↔ _
    apply (ih (join a x)).trans
    simp [two,and_assoc]

theorem fixed_iff (a : Arrival) (xs : List Arrival) :
    finish a xs = a ↔ ∀ x ∈ xs, below x a := by
  constructor
  · intro h
    exact ((upper ..).mp (show below (finish a xs) a by rw [h]; exact idem a)).2
  intro h
  have u := (upper a xs a).mpr ⟨idem a,h⟩
  have v := ((upper a xs (finish a xs)).mp (idem _)).1
  exact v.symm.trans ((comm ..).trans u)

theorem all_choices (a : Arrival) (xs : List Arrival) :
    finish a xs = a ↔ ∀ ys, (∀ y ∈ ys, y ∈ xs) → finish a ys = a := by
  constructor
  · intro h ys subset
    exact (fixed_iff ..).mpr fun y m => (fixed_iff ..).mp h y (subset y m)
  exact fun h => h xs (fun _ m => m)

theorem one_matters (a : Arrival) (xs : List Arrival) :
    finish a xs ≠ a ↔ ∃ x ∈ xs, join a x ≠ a := by
  simp [fixed_iff,below]

end Obligations.Audit.BookExamination
