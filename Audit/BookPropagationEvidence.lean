import Audit.BookPropagationFiling
import Audit.RegistryBranches
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E)
  (t : BookColumns.Table refs H K V) (b : Assessment H Unit) (r : Profile)
local notation "D" => BookColumns.book refs t
local notation "A" => assess b r
local notation "Valid" => validAt refs (BookColumns.plan refs t) b r


abbrev Seeds := ∀ i, RegistrySearch.Evidence (row refs D i) A

def reports (seed : Seeds refs t b r) (i : I) : List (Report K V) :=
  letI : Decidable ((row refs D i).applies A) :=
    show Decidable (t.active i b = true) from inferInstance
  RegistryBranches.lines _ _ (seed i)

theorem reports_exact (seed : Seeds refs t b r) (valid : Valid) :
    exactRows refs t b r (reports refs t b r seed) := by
  intro i x
  letI : Decidable ((row refs D i).applies A) :=
    show Decidable (t.active i b = true) from inferInstance
  unfold reports
  rw [RegistryBranches.member (row refs D i) A (seed i) (valid i)]
  constructor
  · intro h
    by_cases on : t.active i b = true
    · exact .inl ⟨on,h.1 on⟩
    exact .inr ⟨on,h.2 on⟩
  · rintro (⟨on,w⟩ | ⟨off,w⟩)
    · exact ⟨fun _ => w,fun off => False.elim (off on)⟩
    exact ⟨fun on => False.elim (off on),fun _ => w⟩

end Obligations.Audit.BookPropagation
