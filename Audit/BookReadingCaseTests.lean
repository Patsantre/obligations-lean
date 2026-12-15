import Audit.BookReadingCaseModel
namespace Obligations.Audit.BookReadingCase
open BookSemantic BookBeneficiary BookFill Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Composition
def run (r : BookCoercion.Reading) (court : Nat) (xs requested : List Point) :=
  (court == amount r) && BookCurve.together xs requested

theorem exact105 (r : BookCoercion.Reading) (court : Nat) (xs requested : List Point) :
    run r court xs requested = true ↔
      combined.admissible (sample r xs) ∧ (∀ p ∈ requested, p.reimbursed ≤ 450) ∧
        ∃ x w, Witness combined (sample r xs) (x,w) ∧ w .court = court ∧ extendsRows x.share requested := by
  rw [run,Bool.and_eq_true,beq_iff_eq,BookCurve.together_exact r]
  constructor
  · rintro ⟨rfl,h,b,x,g,t⟩
    obtain ⟨w,e⟩ := lift_witness _ _ g
    exact ⟨h,b,x,w,e,(project _ _ _ e).2,t⟩
  rintro ⟨h,b,x,w,e,rfl,t⟩
  exact ⟨(project _ _ _ e).2,h,b,x,(project _ _ _ e).1,t⟩

theorem separate (xs ys : List Point) (court : Nat) :
    ¬ (run .author court xs ys = true ∧ run .hypotheticalOrder court xs ys = true) := by
  simp [run,amount]
  omega

theorem concrete :
    run .author 0 [⟨410,25⟩] [⟨420,30⟩] = true ∧
    run .author 9 [⟨410,25⟩] [⟨420,30⟩] = false ∧
    run .hypotheticalOrder 9 [⟨410,25⟩] [⟨420,30⟩] = true ∧
    run .author 0 [⟨410,25⟩] [⟨415,30⟩,⟨420,25⟩] = false := by decide

theorem inhabited (r : BookCoercion.Reading) :
    ∃ a, a.reading = r ∧ combined.admissible a ∧ ∃ o, Witness combined a o :=
  ⟨sample r [BookUnified.firstRecord],rfl,BookSemantic.nonempty r,joint105 _ (BookSemantic.nonempty r)⟩

end Obligations.Audit.BookReadingCase
