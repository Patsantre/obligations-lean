import Audit.BookRepairTests
import Obligations.IndividualDelivery
namespace Obligations.Audit.BookEarliest
open Damages.IndividualDelivery
open Surety (Moment)
variable {I : Type}

def le (a b : Moment) := b.before a = false

theorem trans {a b c : Moment} (h : le a b) (g : le b c) : le a c := by
  simp [le,Moment.before] at *
  omega

variable (xs : List I) (lo hi : I → Moment)
def valid (v : I → Moment) := ∀ i ∈ xs, le (lo i) (v i) ∧ le (v i) (hi i)
def first (v : I → Moment) (x : I) := x ∈ xs ∧ ∀ i ∈ xs, le (v x) (v i)

theorem minimum (x : I) (m : x ∈ xs) :
    ∃ i ∈ xs, ∀ j ∈ xs, le (hi i) (hi j) := by
  induction xs generalizing x with
  | nil => cases m
  | cons a ys ih =>
    by_cases h : ∃ t, t ∈ ys
    · obtain ⟨t,h⟩ := h
      obtain ⟨i,u,v⟩ := ih t h
      by_cases z : le (hi a) (hi i)
      · exact ⟨a,by simp,fun j n => by
          rcases List.mem_cons.mp n with e|k
          · subst j; simp [le,Moment.before]
          exact trans z (v j k)⟩
      exact ⟨i,by simp [u],fun j n => by
        rcases List.mem_cons.mp n with e|k
        · subst j; simp [le,Moment.before] at z ⊢; omega
        exact v j k⟩
    exact ⟨a,by simp,fun j n => by
      rcases List.mem_cons.mp n with e|k
      · subst j; simp [le,Moment.before]
      exact False.elim (h ⟨j,k⟩)⟩

end Obligations.Audit.BookEarliest
