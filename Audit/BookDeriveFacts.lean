import Audit.BookDeriveReceipt
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

open PartialPerformanceConsistency ProperPerformanceConsistency ChoiceConsistency ChoiceOfPerformance
structure OfferFacts (h : PartialPerformanceConsistency.History) where
  special : Decidable h.enrichment.specialRuleDisplaces
  nature : Decidable h.enrichment.natureExcludesRule
  permits : ∀ s, Decidable (h.enrichment.permits s h.offer)

structure StandardsFacts (h : ProperPerformanceConsistency.History I R T) where
  covered : Decidable (Covered h.standards)
  meets : Decidable (h.standards.Proper h.tender)

def available (d : Declaration P) := Decidable (d.agreement.available d.selected)

def Needed : (p : Paragraph) → (args : (entry p).schema.Parameters) →
    Assessment (instanceAt p args).History (instanceAt p args).Reading → Type
  | ⟨.notion,⟨1,_⟩⟩, _, a => OfferFacts a.history
  | ⟨.notion,⟨3,_⟩⟩, ⟨_,_⟩, a => available a.history
  | ⟨.performance,⟨0,_⟩⟩, ⟨_,_,_,_⟩, a => StandardsFacts a.history
  | _,_,_ => Unit

noncomputable def classicalInput (p : Paragraph) (args : (entry p).schema.Parameters)
    (a : Assessment (instanceAt p args).History (instanceAt p args).Reading) : Needed p args a := by
  unfold Needed
  split
  · exact ⟨Classical.propDecidable _,Classical.propDecidable _,fun _ => Classical.propDecidable _⟩
  · exact Classical.propDecidable _
  · exact ⟨Classical.propDecidable _,Classical.propDecidable _⟩
  · exact ()

def Program (p : Paragraph) :=
  ∀ args : (entry p).schema.Parameters, ∀ a, Needed p args a →
    {x : Option (instanceAt p args).Outcome //
     (instanceAt p args).model.admissible a →
       ∃ y, x = some y ∧ Witness (instanceAt p args).model a y}

def constant {p} (f : Recipe p) : Program p := fun args a _ => f args a

def permission (h : PartialPerformanceConsistency.History) (f : OfferFacts h) :
    Decidable (∃ s, h.enrichment.permits s h.offer) := by
  let q := fun s => h.enrichment.permits s h.offer
  letI : ∀ s, Decidable (q s) := f.permits
  apply decidable_of_iff (q .statute ∨ q .otherLegalAct ∨ q .terms ∨ q .custom ∨ q .nature)
  constructor
  · rintro (e|e|e|e|e) <;> exact ⟨_,e⟩
  · rintro ⟨s,e⟩
    cases s <;> simp [q,e]

def offerResult (h : PartialPerformanceConsistency.History) (f : OfferFacts h) :
    PartialPerformanceConsistency.Outcome :=
  letI := f.special
  letI := f.nature
  letI := permission h f
  if (¬ h.enrichment.specialRuleDisplaces ∧ ¬ h.enrichment.natureExcludesRule) ∧
      (0 < h.offer.offered ∧ h.offer.offered < h.offer.due) then
    if ∃ s, h.enrichment.permits s h.offer then .acceptanceRequired else .refusalAllowed
  else .outside311

def offer : Program ⟨.notion,1⟩ := by
  intro _ a f
  refine ⟨some (offerResult a.history f),fun valid => ?_⟩
  obtain ⟨y,w⟩ := partialOffer_realizable a valid
  refine ⟨y,congrArg some ?_,w⟩
  have hy := w.1
  unfold offerResult
  cases y <;> simp only [partialOffer] at hy
  · exact if_neg hy
  · rw [if_pos ⟨hy.1,hy.2.1⟩,if_neg (fun ⟨s,e⟩ => hy.2.2 s e)]
  · rw [if_pos ⟨hy.1,hy.2.1⟩,if_pos hy.2.2]

end Obligations.Audit.BookDerive
