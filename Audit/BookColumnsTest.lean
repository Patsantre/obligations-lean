import Audit.BookColumns
namespace Obligations.Audit.BookColumns
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
variable {I C E H K : Type} {V : K → Type}

open IdentityCompact LocalVariants
variable (refs : I → Reference C E) (t : Table refs H K V) (b : Assessment H Unit) (r : Profile)
  (ids : List I) (o : Outcome K V)

theorem subset (good : ∀ i ∈ ids, validUse (row refs (book refs t) i) (assess b r))
    (ok : ∀ i ∈ ids, accepts refs t b r o i) (ks : List K) :
    passesTest refs (plan refs t) r ⟨b,ids,ks⟩ := by
  let d := book refs t
  let a := assess b r
  let explainsHere := fun (s : Slot refs) (x : Answer refs d s) =>
    Witness (localAt refs d s).model (inputs refs d a s) x ∧ extendsReport o ((t.source s).report x)
  letI := Classical.propDecidable
  let chosen := fun s => if h : ∃ x, explainsHere s x then some h.choose else none
  refine ⟨good,combine refs d o chosen,?_⟩
  intro i m on
  have yes : ∃ x, explainsHere (index refs i) x := ok i m on
  refine ⟨yes.choose,yes.choose_spec.1,?_⟩
  have fit : extendsReport (combine refs d o chosen) (recordAt refs d i yes.choose) :=
    (IdentityCompact.split ..).mpr ⟨yes.choose_spec.2,fun _ => dif_pos yes⟩
  rintro (k|s) v eq
  · by_cases mem : k ∈ ks
    · exact fit (.inl k) v (by simpa [thin,mem] using eq)
    · simp [thin,mem] at eq
  exact fit (.inr s) v eq

end Obligations.Audit.BookColumns
