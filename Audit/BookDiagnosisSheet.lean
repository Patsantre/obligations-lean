import Audit.BookDiagnosisTest
import Audit.BookDocumentRows
namespace Obligations.Audit.BookDiagnosis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open BookCoherence (World answers)
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (tb : BookColumns.Table refs H K V)
  (tag : Assessment H Unit → K → T) (scope : Assessment H Unit → Prop)
  (r : Profile) (o : Outcome K V)
local notation "D" => BookColumns.book refs tb
local notation "P" => BookColumns.plan refs tb
local notation "W" => World refs P T

def options (s : Slot refs) (t : Assessment (localAt refs D s).History (localAt refs D s).Reading)
    (x : Answer refs D s) :=
  Witness (localAt refs D s).model t x ∧ extendsReport o ((tb.source s).report x)

noncomputable def fixedSheet : W := by
  letI := Classical.propDecidable
  rintro ⟨k,t⟩
  cases k with
  | inl k => exact o k
  | inr s => exact if h : ∃ x, options refs tb o s t x then some h.choose else none

theorem fromSheet (g : Group)
    (ok : ∀ b, scope b → ∀ i, (refs i).number ∈ g →
      tb.active i b = true ∧ LocalVariants.validUse (row refs D i) (assess b r) ∧
      BookColumns.accepts refs tb b r o i) :
    possible refs P tag scope r g := by
  refine ⟨fixedSheet refs tb o,?_⟩
  rintro ⟨⟨b,hb⟩,i⟩ m
  obtain ⟨on,valid,acc⟩ := ok b hb i m
  refine ⟨on,valid,fun _ => ?_⟩
  have h : ∃ x, options refs tb o (index refs i) (inputs refs D (assess b r) (index refs i)) x := acc on
  refine ⟨h.choose,?_,h.choose_spec.1,h.choose_spec.2⟩
  simp only [BookCoherence.atHistory,BookCoherence.label,fixedSheet,dif_pos h]

theorem toSheet (b : Assessment H Unit) (w : W) (i : I)
    (ok : answers refs P tag r b i w) :
    BookColumns.accepts refs tb b r (fun k => w ⟨.inl k,tag b k⟩) i := by
  intro on
  obtain ⟨x,_,h,e⟩ := ok on
  exact ⟨x,h,e⟩

end Obligations.Audit.BookDiagnosis
