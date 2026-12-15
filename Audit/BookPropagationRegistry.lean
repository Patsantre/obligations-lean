import Audit.BookPropagationBranch
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E)
  (t : BookColumns.Table refs H K V) (b : Assessment H Unit) (r : Profile)
local notation "D" => BookColumns.book refs t
local notation "A" => assess b r
local notation "Valid" => validAt refs (BookColumns.plan refs t) b r

variable (pref : Preference K V)

theorem no_split (valid : Valid) {rows : I → List (Report K V)} (h : exactRows refs t b r rows)
    (i : I) (bad : ¬ mergeable rows pref i) :
    (refs i).number = ⟨.security,4⟩ ∨ (refs i).number = ⟨.security,11⟩ ∨
    (refs i).number = ⟨.security,19⟩ ∨ (refs i).number = ⟨.security,21⟩ := by
  apply (BookPins.classification refs i).mp
  apply Classical.byContradiction
  intro fix
  apply bad
  intro x hx _ y hy _
  have eq := single refs t b r rows valid h i fix x y hx hy
  subst y
  refine ⟨x,hx,?_⟩
  intro k v hit
  exact ⟨v,v,hit,hit,(pref.select k v v).elim id id⟩

def passes :=
  validAt refs (BookColumns.plan refs t) b r ∧
  ∃ rows, exactRows refs t b r rows ∧ ∃ branch, restricts rows pref branch ∧ live branch

theorem exact_at (fallback : Outcome K V) :
    passes refs t b r pref ↔
      Valid ∧ ∃ o, ∀ i, BookColumns.accepts refs t b r o i := by
  constructor
  · rintro ⟨ok,rows,h,branch⟩
    obtain ⟨o,w⟩ := (branch_exact rows pref fallback).mpr branch
    exact ⟨ok,o,fun i => (local_exact refs t b r rows h i o).mp (w i)⟩
  rintro ⟨ok,o,w⟩
  obtain ⟨rows,h⟩ := enumerate refs t b r ok
  exact ⟨ok,rows,h,(branch_exact rows pref fallback).mp
    ⟨o,fun i => (local_exact refs t b r rows h i o).mpr (w i)⟩⟩

theorem registry_exact (fallback : Outcome K V) (scope : Assessment H Unit → Prop) :
    works refs (BookColumns.plan refs t) scope r ↔
      ∀ b, scope b → passes refs t b r pref := by
  rw [BookColumns.compatible]
  exact forall_congr' fun x => forall_congr' fun _ => (exact_at refs t x r pref fallback).symm

theorem all105 {J : Type} (whereAt : Paragraph → J → Address C E)
    (table : BookColumns.Table (refsAt whereAt) H K V)
    (fallback : Outcome K V) (scope : Assessment H Unit → Prop) :
    (∀ x, scope x → ∀ js ks, completeTest whereAt (BookColumns.plan _ table) sarbash x js ks) ↔
      ∀ x, scope x → passes _ table x sarbash pref := by
  rw [← all_paragraphs,registry_exact _ _ _ pref fallback]

end Obligations.Audit.BookPropagation
