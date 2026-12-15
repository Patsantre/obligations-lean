import Audit.BookReleaseFirst
namespace Obligations.Audit.BookRelease
open IndependentGuarantee IndependentGuarantee.Termination
open Surety (Moment)
variable {K P : Type}

def guaranteed (events : List Fact) (f : Fact) :=
  f ∈ events ∧ ∀ e ∈ events, e = f ∨ BookDispatch.strict f.time e.time = .ok true

theorem forced (events : List Fact) (f : Fact) :
    guaranteed events f ↔ ∀ o, initial events f o := by
  constructor
  · rintro ⟨m,h⟩ o
    refine ⟨m,fun e he => ?_⟩
    rcases h e he with eq|exactTime
    · subst e; simp [BookDispatch.le]
    exact of_decide_eq_true ((BookDispatch.precise ..).mp exactTime (o f) (o e))
  intro h
  refine ⟨(h (fun _ => 0)).1,?_⟩
  intro e he
  by_cases eq : e = f
  · exact .inl eq
  right
  apply (BookDispatch.precise ..).mpr
  intro i j
  have le := (h (fun x => if x = f then i else j)).2 e he
  simp [atTime,eq] at le
  exact decide_eq_true le

def fixed (events : List Fact) (f : Fact) := events.contains f &&
  events.all (fun e => e == f || match BookDispatch.strict f.time e.time with
    | .ok true => true
    | _ => false)

theorem fixed_iff (events : List Fact) (f : Fact) :
    fixed events f = true ↔ ∀ o, initial events f o := by
  rw [← forced]
  simp only [fixed,guaranteed,Bool.and_eq_true,BookAutonomy.membership,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  cases BookDispatch.strict f.time e.time with
  | error => simp
  | ok b => cases b <;> simp

end Obligations.Audit.BookRelease
