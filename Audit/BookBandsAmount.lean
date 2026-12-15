import Audit.BookBandsScope
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (cut : Option Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "R" => gather t key tr part w day cut xs (MProd.mk empty empty)
local notation "P" => protection t key tr part u w day xs cut

local notation "units" => protectedUnit t key tr part w day cut xs u

theorem confirmed_count : (P).confirmed = count (units true) u.past := by
  rw [protection_impl]
  exact measure t key tr part w day cut xs u true

theorem upper_count :
    (P).confirmed + (P).undecided = count (units false) u.past := by
  have le : count (units true) u.past ≤ count (units false) u.past :=
    mono_count _ (fun j _ => eligible t key tr part w day cut xs u j)
  rw [protection_impl]
  simp only [Protected.fromBands,measure]
  omega

theorem gap_count :
    (P).undecided = count (fun j => units false j ∧ ¬units true j) u.past := by
  have total := upper_count t key tr part w day cut xs u
  have known := confirmed_count t key tr part w day cut xs u
  have separate (j : Nat) (_ : j < u.past) (a : units true j) :
      ¬(units false j ∧ ¬units true j) := fun b => b.2 a
  have eq (j : Nat) (_ : j < u.past) :
      units false j ↔ units true j ∨ (units false j ∧ ¬units true j) := by
    by_cases h : units true j
    · exact ⟨fun _ => Or.inl h,fun _ => eligible t key tr part w day cut xs u j h⟩
    simp [h]
  rw [congr_count _ eq,disjoint_count _ separate,known] at total
  exact Nat.add_left_cancel total

variable (ys : List (Submission Id Party))
local notation "Q" => protection t key tr part u w day ys cut

theorem inclusion (sub : ∀ a ∈ xs, a ∈ ys) :
    (P).confirmed ≤ (Q).confirmed ∧
      (P).confirmed + (P).undecided ≤ (Q).confirmed + (Q).undecided := by
  have lift (term certain : Bool) (j : Nat) :
      present t key tr part w day cut xs term certain j →
        present t key tr part w day cut ys term certain j := by
    rintro ⟨x,m,h⟩
    exact ⟨x,sub x m,h⟩
  have le (c : Bool) : count (units c) u.past ≤
      count (protectedUnit t key tr part w day cut ys u c) u.past := by
    apply mono_count
    exact fun j _ h => ⟨h.1,h.2.1.imp id (lift true c j),h.2.2.imp id (lift false c j)⟩
  rw [upper_count,upper_count,confirmed_count,confirmed_count]
  exact ⟨le true,le false⟩

theorem same_submissions (same : ∀ a, a ∈ xs ↔ a ∈ ys) : P = Q := by
  have h := inclusion t key tr part w day cut xs u ys (fun a => (same a).mp)
  have g := inclusion t key tr part w day cut ys u xs (fun a => (same a).mpr)
  suffices (P).confirmed = (Q).confirmed ∧ (P).undecided = (Q).undecided by
    generalize P = a, Q = b at this ⊢
    cases a
    cases b
    simp only [Protected.mk.injEq]
    exact this
  omega

end Obligations.Audit.BookBands
