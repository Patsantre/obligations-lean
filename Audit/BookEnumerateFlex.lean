import Audit.BookEnumerateCharge
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def outcomes : (p : Paragraph) → (args : (entry p).schema.Parameters) →
    Assessment (instanceAt p args).History (instanceAt p args).Reading →
    List (instanceAt p args).Outcome
  | ⟨.security,⟨4,_⟩⟩, _, a => penalty a
  | ⟨.security,⟨11,_⟩⟩, _, a => filing a.history
  | ⟨.security,⟨19,_⟩⟩, _, a => losses a.history
  | ⟨.security,⟨21,_⟩⟩, _, a => charges a.history
  | _,_,_ => []

def flexible : Paragraph → Bool
  | ⟨.security,⟨4,_⟩⟩ | ⟨.security,⟨11,_⟩⟩ | ⟨.security,⟨19,_⟩⟩ | ⟨.security,⟨21,_⟩⟩ => true
  | _ => false

theorem classification (p : Paragraph) : flexible p = !LocalVariants.fixed p := by
  have check : ParagraphReview.paragraphs.all
    (fun q => flexible q == !LocalVariants.fixed q) = true := rfl
  exact eq_of_beq (List.all_eq_true.mp check p (ParagraphReview.covers p))

theorem exact_outcomes (p : Paragraph) (args : (entry p).schema.Parameters)
    (a : Assessment (instanceAt p args).History (instanceAt p args).Reading)
    (flex : flexible p = true) (valid : (instanceAt p args).model.admissible a)
    (x : (instanceAt p args).Outcome) :
    x ∈ outcomes p args a ↔ Witness (instanceAt p args).model a x := by
  unfold flexible at flex
  split at flex
  · exact penalty_exact a valid x
  · exact filing_exact a x
  · exact losses_exact a valid x
  · exact charges_exact a x
  contradiction

end Obligations.Audit.BookEnumerate
