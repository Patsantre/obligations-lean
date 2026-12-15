import Audit.BookVersionsCatalogFault
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

def firstHit {A B : Type} (f : A → Option B) : List A → Option B
  | [] => none
  | x :: xs => match f x with
    | some b => some b
    | none => firstHit f xs

theorem hits {A B : Type} (f : A → Option B) (xs : List A) :
    match firstHit f xs with
    | none => ∀ x, x ∈ xs → f x = none
    | some b => ∃ x, x ∈ xs ∧ f x = some b := by
  induction xs with
  | nil => simp [firstHit]
  | cons a xs ih =>
    rw [firstHit]
    cases e : f a with
    | some b => exact ⟨a,List.mem_cons_self ..,e⟩
    | none =>
      cases h : firstHit f xs <;> rw [h] at ih
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact e
        exact ih x m
      obtain ⟨x,m,hx⟩ := ih
      exact ⟨x,List.mem_cons_of_mem _ m,hx⟩

abbrev Conflict (I : Type) := I × I × Clash

variable (rows : I → Row) (ids : List I)
def against (i : I) := firstHit (fun j => (mismatch (rows i) (rows j)).map (fun c => (i,j,c))) ids
def diagnose : Option (Conflict I) := firstHit (against rows ids) ids

theorem diagnosis :
    match diagnose rows ids with
    | none => ∀ i, i ∈ ids → ∀ j, j ∈ ids → compatibleRows (rows i) (rows j)
    | some (i,j,c) => i ∈ ids ∧ j ∈ ids ∧ evidence (rows i) (rows j) c := by
  have main := hits (against rows ids) ids
  unfold diagnose
  cases e : firstHit (against rows ids) ids <;> rw [e] at main
  · intro i hi j hj
    have a := main i hi
    have sub := hits (fun k => (mismatch (rows i) (rows k)).map (fun c => (i,k,c))) ids
    unfold against at a
    rw [a] at sub
    have m := sub j hj
    have spec := mismatch_spec (rows i) (rows j)
    cases h : mismatch (rows i) (rows j) <;> rw [h] at spec m
    · exact spec
    contradiction
  obtain ⟨i,hi,found⟩ := main
  have sub := hits (fun k => (mismatch (rows i) (rows k)).map (fun c => (i,k,c))) ids
  unfold against at found
  rw [found] at sub
  obtain ⟨j,hj,h⟩ := sub
  have spec := mismatch_spec (rows i) (rows j)
  cases eq : mismatch (rows i) (rows j) <;> rw [eq] at spec h
  · contradiction
  simp only [Option.map,Option.some.injEq] at h
  subst_vars
  exact ⟨hi,hj,spec⟩

end Catalog

end Obligations.Audit.BookFill.Versions
