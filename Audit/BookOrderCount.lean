import Audit.BookOrderCompetition
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Portfolio
variable (vs : I → Input P)

def occurrences (n : Nat) : List I → Nat
  | [] => 0
  | x :: xs => (if reference (vs x) = n then 1 else 0) + occurrences n xs

theorem once (n : Nat) (ids : List I) :
    occurrences vs n (unique vs ids) = if n ∈ ids.map (reference ∘ vs) then 1 else 0 := by
  induction ids with
  | nil => simp [unique,occurrences]
  | cons i ids ih =>
    rw [unique,List.map_cons]
    simp only [Function.comp_apply,List.mem_cons]
    by_cases eq : reference (vs i) = n
    · subst n
      split <;> rename_i h <;> simp [occurrences,ih,h]
    split <;> simp [occurrences,ih,eq,Ne.symm eq]

theorem inserted {x : I} {xs ys : List I} (h : Insert x xs ys) (n : Nat) :
    occurrences vs n ys = (if reference (vs x) = n then 1 else 0) + occurrences vs n xs := by
  induction h with
  | here => rfl
  | next _ _ ih => rw [occurrences,occurrences,ih]; omega

theorem preserved {xs ys : List I} (h : Reorder xs ys) (n : Nat) :
    occurrences vs n ys = occurrences vs n xs := by
  induction h with
  | nil => rfl
  | cons _ ins ih => rw [inserted vs ins,ih,occurrences]

theorem exactly_once {ids order : List I} (h : Reorder (unique vs ids) order)
    (i : I) (m : i ∈ ids) : occurrences vs (reference (vs i)) order = 1 := by
  rw [preserved vs h,once,if_pos (show reference (vs i) ∈ ids.map (reference ∘ vs) from List.mem_map_of_mem (reference ∘ vs) m)]

end Portfolio
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
