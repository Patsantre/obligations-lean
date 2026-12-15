import Audit.BookAwarenessLink
namespace Obligations.Audit.BookAwareness
open ClaimTransfer
variable {K P : Type}
open Priority
open Surety (Moment)

def bears (facts : List Observation) (x : Observation) :=
  risk facts x = .ok (some ⟨⟨1,2,⟨0,0⟩,100⟩,4,100,false,true⟩)

theorem recognized (xs : List Observation) (x : Observation) (h : valid xs) :
    bears xs x ↔ ∃ z ∈ xs, visible z x = true := by
  simp [bears,computed xs x h]

theorem joint (yes no : List Observation) (h : valid yes) :
    check yes no = true ↔ ∃ xs, valid xs ∧ (∀ x ∈ yes, bears xs x) ∧ (∀ x ∈ no, ¬bears xs x) := by
  constructor
  · intro test
    simp [check,List.all_eq_true] at test
    refine ⟨yes,h,fun x m => (recognized _ _ h).mpr ⟨x,m,by simp [visible,Moment.before]⟩,?_⟩
    intro x m b
    obtain ⟨y,n,l⟩ := (recognized _ _ h).mp b
    rw [test y n x m] at l
    contradiction
  rintro ⟨xs,v,a,b⟩
  apply (exact ..).mpr
  refine ⟨xs,fun x m => (recognized _ _ v).mp (a x m),?_⟩
  intro z m y n
  rw [← Bool.not_eq_true]
  exact fun l => b z m ((recognized _ _ v).mpr ⟨y,n,l⟩)

def row (a b : Nat) : Observation := ⟨⟨a,0⟩,⟨b,0⟩⟩
theorem crossing : check [row 3 8,row 5 6] [row 4 7] = true ∧
    check [row 3 8,row 5 6] [row 4 8] = false := by constructor <;> rfl

end Obligations.Audit.BookAwareness
