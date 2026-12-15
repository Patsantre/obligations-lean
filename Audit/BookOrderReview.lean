import Audit.BookOrderStamps
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
variable (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
  (ref : I → Nat) (ids : List I)

def keyOf (i : I) := comparison (vs i).deal.effective (ref i)
def observedAt := details j rows vs (keyOf vs ref)
def review : Option Bool :=
  if ready j rows vs ids then some (feasible (observedAt j rows vs ref) ids) else none

theorem missing :
    review j rows vs ref ids = none ↔ ∃ i ∈ ids, parse j rows (vs i) = none := by
  rw [← absent j rows vs (keyOf vs ref) ids]
  unfold review verify
  split <;> simp

theorem review_exact :
    review j rows vs ref ids = some true ↔ ∃ r, chronological r ∧
      ∀ i ∈ ids, confirms j rows (vs i) (keyOf vs ref i) r := by
  by_cases ok : ready j rows vs ids = true
  · rw [review,if_pos ok,Option.some.injEq,feasible_exact]
    have eq (i) (m : i ∈ ids) (f) :
        accepts (observedAt j rows vs ref i) f ↔ confirms j rows (vs i) (keyOf vs ref i) f := by
      have present := List.all_eq_true.mp ok i m
      cases h : parse j rows (vs i) with
      | none => rw [h] at present; contradiction
      | some t =>
        rw [read_back _ _ _ _ _ _ h]
        simp only [observedAt,details,readAt,h,Option.getD]
    exact ⟨fun ⟨f,c,h⟩ => ⟨f,c,fun i m => (eq i m f).mp (h i m)⟩,
      fun ⟨f,c,h⟩ => ⟨f,c,fun i m => (eq i m f).mpr (h i m)⟩⟩
  rw [review,if_neg ok]
  refine iff_of_false (by simp) ?_
  rintro ⟨f,_,all⟩
  apply ok
  apply List.all_eq_true.mpr
  intro i m
  obtain ⟨t,h,_⟩ := (confirmed ..).mp (all i m)
  rw [h]
  rfl

theorem weak (h : review j rows vs ref ids = some true) :
    verify j rows vs (keyOf vs ref) ids = some true := by
  obtain ⟨r,_,ok⟩ := (review_exact ..).mp h
  exact (verify_exact ..).mpr ⟨r,ok⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
