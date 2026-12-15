import Audit.BookForfeitBounds
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let rest := subsets xs
               rest ++ rest.map (x :: ·)

theorem filtered (l : List Nat) (m : Mask) : l.filter m ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons j js ih =>
    cases a : m j <;> simp [subsets,List.filter,a]
    · exact List.mem_append_of_mem_left _ ih
    · exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def possibleSums (i : Incident K P) (t : Tariff) (p : Period) (day : Nat) :=
  let days := (offsets p day).map (p.firstDay + ·)
  (subsets days).map fun xs => charge i t p day (fun d => decide (d ∈ xs))

theorem reachable (i : Incident K P) (t : Tariff) (p : Period) (day n : Nat) :
    n ∈ possibleSums i t p day ↔ ∃ m, charge i t p day m = n := by
  unfold possibleSums
  rw [List.mem_map]
  constructor
  · rintro ⟨xs,_,h⟩
    exact ⟨_,h⟩
  rintro ⟨m,rfl⟩
  let days := (offsets p day).map (p.firstDay + ·)
  refine ⟨days.filter m, filtered days m, ?_⟩
  unfold charge tally
  rw [onDays i p day _ m false]
  · rfl
  intro j hj
  have he : p.firstDay + j ∈ days := List.mem_map.mpr ⟨j,hj,rfl⟩
  simp [List.mem_filter,he]

theorem unique_sum (i : Incident K P) (t : Tariff) (p : Period) (d n : Nat) :
    (∀ m, charge i t p d m = n) ↔
      charge i t p d (fun _ => false) = n ∧ charge i t p d (fun _ => true) = n := by
  constructor
  · exact fun h => ⟨h _, h _⟩
  rintro ⟨a,b⟩ m
  have := extremes i t p d m
  omega

end Obligations.Audit.BookForfeit
