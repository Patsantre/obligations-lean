import Audit.BookPropagationBound
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (rows : I → List (Report K V))

theorem step (n : Nat) (ok : unchanged rows n) : unchanged rows (n+1) := by
  intro i x _ good k v hit
  have h := good k v hit
  refine ⟨h,?_⟩
  intro j
  obtain ⟨y,mem,ay,p⟩ := h.2 j
  exact ⟨y,mem,ok j y mem ay,p⟩

theorem steady (n m : Nat) (h : n ≤ m) (ok : unchanged rows n) : unchanged rows m := by
  induction h with
  | refl => exact ok
  | step _ ih => exact step rows _ ih

variable (ids : List I)
theorem final_row (all : ∀ i, i ∈ ids) (i : I) (x : Report K V) (hit : x ∈ rows i) :
    respects (survives rows) x ↔ respects (round rows (bound rows ids)) x := by
  refine ⟨fun h k v e => h k v e _,?_⟩
  intro valid
  obtain ⟨m,le,ok⟩ := stops rows ids all
  have good (n) : respects (round rows n) x := by
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ih =>
      by_cases h : m ≤ n
      · exact steady rows m n h ok i x hit ih
      exact fun k v e => decreases rows (by omega : n + 1 ≤ bound rows ids) k v (valid k v e)
  exact fun k v e n => good n k v e

theorem bounded (all : ∀ i, i ∈ ids) :
    live rows ↔ ∀ i ∈ ids, ∃ x ∈ rows i, respects (round rows (bound rows ids)) x := by
  refine ⟨fun h i _ => h _ i,?_⟩
  intro ok n i
  obtain ⟨x,hit,h⟩ := ok i (all i)
  exact ⟨x,hit,fun k v e => ((final_row rows ids all i x hit).mpr h) k v e n⟩

end Obligations.Audit.BookPropagation
