import Audit.BookIdentityJoint
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}

open LocalVariants

noncomputable def standard (q : Paragraph) (args : (entry q).schema.Parameters)
    (b : Assessment (instanceAt q args).History (instanceAt q args).Reading) :
    Option (instanceAt q args).Outcome :=
  let _ := Classical.propDecidable
  if h : ∃ x, Witness (instanceAt q args).model b x then some (Classical.choose h) else none

theorem standard_result (q : Paragraph) (args : (entry q).schema.Parameters)
    (b : Assessment (instanceAt q args).History (instanceAt q args).Reading)
    (valid : (instanceAt q args).model.admissible b) (fix : fixed q = true)
    (x : (instanceAt q args).Outcome) (wx : Witness (instanceAt q args).model b x) :
    ∃ y, standard q args b = some y ∧ Witness (instanceAt q args).model b y ∧
      same q (instanceAt q args).model b x y := by
  have h : ∃ y, Witness (instanceAt q args).model b y := ⟨x,wx⟩
  unfold standard
  rw [dif_pos h]
  exact ⟨_,rfl,Classical.choose_spec h,fixed_same q fix args b x _ valid wx (Classical.choose_spec h)⟩

theorem coverage :
    (ParagraphReview.paragraphs.filter fixed).length = 101 ∧
    ∀ q, fixed q = false ↔ q ∈ [⟨.security,4⟩,⟨.security,11⟩,⟨.security,19⟩,⟨.security,21⟩] := by
  refine ⟨rfl,fun q => ?_⟩
  rw [← RegistryViews.numbers,RegistryViews.needed]

end Obligations.Audit.BookFill.Identity
