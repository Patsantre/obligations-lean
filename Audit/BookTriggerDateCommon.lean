import Audit.BookAssentTests
import Obligations.FutureClaim
namespace Obligations.Audit.BookTriggerDate
open ClaimTransfer
variable {K P : Type}
open Future
open Surety (Moment)

structure Row where
  available : Moment
  observed : Moment

def expected (agreed cutoff : Moment) (x : Row) :=
  later x.available (later agreed cutoff)

def fits (agreed cutoff : Moment) (xs : List Row) :=
  ∀ x ∈ xs, expected agreed cutoff x = x.observed

theorem schedule [DecidableEq K] {I : Type} (d : Deal K P I) (r : Right K P I)
    (reg : Register K) (cut cutoff observed : Moment) (h : d.statute = none) :
    ({d with clock := .notBefore cutoff}).scheduled r reg cut = .ok (some observed) ↔
      expected d.agreed cutoff ⟨r.available,observed⟩ = observed := by
  rw [Deal.scheduledByDate {d with clock := .notBefore cutoff} _ _ _ (some cutoff) h rfl]
  simp [expected]

theorem alternative (a t : Moment) (x : Row) :
    expected a t x = t ∨ expected a t x = expected a a x := by
  have self : a.before a = false := by simp [Moment.before]
  unfold expected later
  rw [self]
  by_cases h : a.before t = true
  · by_cases k : x.available.before t = true
    · simp [h,k]
    have z : x.available.before a = false := by simp [Moment.before] at *; omega
    simp [h,k,z]
  simp [h]

def candidates (a : Moment) (xs : List Row) := a :: xs.map Row.observed
def solutions (a : Moment) (xs : List Row) :=
  (candidates a xs).filter fun t => xs.all fun x => expected a t x == x.observed

theorem member (a t : Moment) (xs : List Row) :
    t ∈ solutions a xs ↔ t ∈ candidates a xs ∧ fits a t xs := by
  simp [solutions,List.mem_filter,List.all_eq_true,fits]

theorem exact (a : Moment) (xs : List Row) :
    (∃ t, t ∈ solutions a xs) ↔ ∃ t, fits a t xs := by
  constructor
  · exact fun ⟨t,h⟩ => ⟨t,((member ..).mp h).2⟩
  rintro ⟨t,h⟩
  by_cases m : t ∈ candidates a xs
  · exact ⟨t,(member ..).mpr ⟨m,h⟩⟩
  refine ⟨a,(member ..).mpr ⟨by simp [candidates],fun x mem => ?_⟩⟩
  rcases alternative a t x with e|e
  · have eq := e.symm.trans (h x mem)
    exact False.elim (m (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x,mem,eq.symm⟩))))
  exact e.symm.trans (h x mem)

end Obligations.Audit.BookTriggerDate
