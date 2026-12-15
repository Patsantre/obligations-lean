import Audit.BookBandsCollect
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (cut : Option Moment) (xs : List (Submission Id Party))

variable (term certain : Bool) (i : Nat)
def seen (r : Pair) := hit (bands certain (if term then r.snd else r.fst)) i

def weight (f : Submission Id Party) :=
  if term then f.procedure.weight w f.filedOn day else
    match cut with
    | none => Weight.none
    | some m => atCut f m

def supports (f : Submission Id Party) :=
  admitted t key tr part day f = true ∧ inside f.portion i ∧
  accepts certain (weight w day cut term f)

def present := ∃ f ∈ xs, supports t key tr part w day cut term certain i f

theorem one_step (f : Submission Id Party) (r : Pair) :
    ∃ z, step t key tr part w day cut f r = ForInStep.yield z ∧
    (seen term certain i z ↔ seen term certain i r ∨ supports t key tr part w day cut term certain i f) := by
  by_cases a : admitted t key tr part day f = true
  · cases cut <;> cases term <;> rw [step,if_pos a] <;> refine ⟨_,rfl,?_⟩ <;>
      simp [seen,supports,a,weight,add_exact,accepts]
  exact ⟨r,by simp [step,a],by simp [supports,a]⟩

theorem gather_exact (r : Pair) :
    seen term certain i (gather t key tr part w day cut xs r) ↔
      seen term certain i r ∨ present t key tr part w day cut xs term certain i := by
  induction xs generalizing r with
  | nil =>
    change seen term certain i r ↔ _
    simp [present]
  | cons f xs ih =>
    obtain ⟨z,e,h⟩ := one_step t key tr part w day cut term certain i f r
    have move : gather t key tr part w day cut (f::xs) r = gather t key tr part w day cut xs z := by
      unfold gather
      rw [List.forIn_cons,e]
      rfl
    rw [move,ih,h,or_assoc]
    simp only [present,List.mem_cons,or_and_right,exists_or,exists_eq_left]

end Obligations.Audit.BookBands
