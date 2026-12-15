import Audit.BookEarnestAssessment
namespace Obligations.Audit.BookEarnest
open EarnestMoney
open Surety (Moment)
variable {K P : Type}

structure Observation (K P : Type) where
  cut : Moment
  known : Moment
  test : Except Issue (Qualification K P) → Bool

variable [DecidableEq K] [DecidableEq P]
variable (f : EarnestMoney.File K P) (xs : List (Observation K P))
def agrees (e : Evidence) (x : Observation K P) :=
  x.test (({f with evidence := e}).assessThrough x.cut x.known)

def reconciles (e : Evidence) := ∀ x ∈ xs, agrees f e x = true

def check :=
  (alternatives (xs.map Observation.known)).any fun e => xs.all (agrees f e)

theorem exact : check f xs = true ↔ ∃ e, reconciles f xs e := by
  simp only [check,List.any_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨e,_,h⟩
    exact ⟨e,h⟩
  rintro ⟨e,h⟩
  obtain ⟨a,ma,v⟩ := compressed (xs.map Observation.known) e
  refine ⟨a,ma,fun x m => ?_⟩
  obtain ⟨w,u⟩ := v x.known (List.mem_map.mpr ⟨_,m,rfl⟩)
  unfold agrees
  rw [stable f x.cut x.known e a w u]
  exact h x m

theorem shrink (ys : List (Observation K P)) (sub : ∀ y ∈ ys, y ∈ xs)
    (ok : check f xs = true) : check f ys = true := by
  obtain ⟨e,h⟩ := (exact ..).mp ok
  exact (exact ..).mpr ⟨e,fun y m => h y (sub _ m)⟩

end Obligations.Audit.BookEarnest
