import Audit.BookCapTests
import Audit.GuaranteeTerminationConsistency
namespace Obligations.Audit.BookRelease
open IndependentGuarantee IndependentGuarantee.Termination
open Surety (Moment)
variable {K P : Type}

abbrev Order := Fact → Nat
def atTime (o : Order) (f : Fact) := BookDispatch.orderAt f.time (o f)

def initial (events : List Fact) (f : Fact) (o : Order) :=
  f ∈ events ∧ ∀ e ∈ events, BookDispatch.le (atTime o f) (atTime o e)

def favor (f : Fact) : Order := fun e => if e = f then 0 else f.time.ordinal.getD 0

theorem respects (o : Order) (f e : Fact)
    (le : BookDispatch.le (atTime o f) (atTime o e)) : e.before f = false := by
  by_cases d : e.time.day = f.time.day <;>
    cases a : e.time.ordinal <;> cases b : f.time.ordinal <;>
    simp [Fact.before,d,a,b,BookDispatch.le,atTime,BookDispatch.orderAt] at * <;> omega

theorem realizes (f e : Fact) (h : e.before f = false) :
    BookDispatch.le (atTime (favor f) f) (atTime (favor f) e) := by
  by_cases eq : e = f
  · subst e; simp [BookDispatch.le]
  by_cases d : e.time.day = f.time.day <;>
    cases a : e.time.ordinal <;> cases b : f.time.ordinal <;>
    simp [Fact.before,d,a,b,BookDispatch.le,atTime,BookDispatch.orderAt,favor,eq] at h ⊢ <;> omega

theorem possible (events : List Fact) (f : Fact) :
    f ∈ firstEvents events ↔ ∃ o, initial events f o := by
  rw [GuaranteeTerminationConsistency.candidate_iff]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨favor f,m,fun e he => realizes f e (h e he)⟩
  rintro ⟨o,m,h⟩
  exact ⟨m,fun e he => respects o f e (h e he)⟩

end Obligations.Audit.BookRelease
