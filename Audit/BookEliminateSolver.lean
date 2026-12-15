import Audit.BookEliminatePivot
namespace Obligations.Audit.BookEliminate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {A : Type} (rel : A → A → Bool)

def scan : Nat → List (List A) → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,r::rs =>
    if guard rel r rs then scan n (prune rel r rs)
    else r.any fun x => scan n (prune rel [x] rs)

def decideRows (rs : List (List A)) := scan rel rs.length rs

theorem empty : possible rel [] :=
  ⟨fun _ => False,by simp,fun _ h => False.elim h,fun _ h => False.elim h⟩

theorem correct (law : Rules rel) (rs : List (List A)) :
    decideRows rel rs = true ↔ possible rel rs := by
  suffices step : ∀ n rows, List.length rows = n → (scan rel n rows = true ↔ possible rel rows) from
    step _ _ rfl
  intro n
  induction n with
  | zero =>
    intro rows len
    cases rows with
    | nil => exact iff_of_true rfl (empty _)
    | cons => contradiction
  | succ n ih =>
    intro rows len
    cases rows with
    | nil => contradiction
    | cons r rs =>
      have l (s : List A) : (prune rel s rs).length = n := by simpa [prune] using len
      rw [scan]
      split
      · rename_i gate
        rw [guarded _ _ _ law gate,ih _ (l r)]
      rw [pivot _ _ _ law,List.any_eq_true]
      exact exists_congr fun x => and_congr_right fun _ => ih _ (l [x])

end Obligations.Audit.BookEliminate
