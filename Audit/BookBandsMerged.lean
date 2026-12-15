import Audit.BookBandsLinkedRange
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "U" => protectedUnit t key tr part w day (some m)
local notation "S" => supports t key tr part w day (some m)
variable (f : Submission Id Party)
local notation "collect" => fun ys => gather t key tr part w day (some m) ys (MProd.mk empty empty)
local notation "detail" => protection t key tr part u w day xs (some m)

theorem hit_bind {α : Type} (ys : List α) (pieces : α → List Band) :
    hit (ys.bind pieces) i ↔ ∃ x ∈ ys, hit (pieces x) i := by
  induction ys with
  | nil => simp [hit]
  | cons a ys ih =>
    change hit (pieces a ++ ys.bind pieces) i ↔ _
    rw [hit_append,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

def merged := coveredUnits u (xs.bind (linkedBands t key tr part w day m xs u certain))

theorem merged_count (active : m.day ≤ day) :
    merged t key tr part w day m xs u certain = count (U xs u certain) u.past := by
  rw [merged,covered_exact]
  apply congr_count
  intro j _
  rw [hit_bind,linked_union _ _ _ _ _ _ _ _ _ _ _ active]
  constructor
  · rintro ⟨hu,g,mem,h⟩
    exact ⟨g,mem,(linked_exact _ _ _ _ _ _ _ _ _ _ _ _ active).mp ⟨hu,h⟩⟩
  rintro ⟨g,mem,h⟩
  exact ⟨h.1,g,mem,((linked_exact _ _ _ _ _ _ _ _ _ _ _ _ active).mpr h).2⟩

theorem merged_exact (active : m.day ≤ day) :
    merged t key tr part w day m xs u true = (detail).confirmed ∧
    merged t key tr part w day m xs u false = upper detail := by
  rw [upper,upper_count,confirmed_count]
  exact ⟨merged_count _ _ _ _ _ _ _ _ _ _ active,merged_count _ _ _ _ _ _ _ _ _ _ active⟩

end Obligations.Audit.BookBands
