import Audit.BookDeriveLiability
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def AccordDischarge_accord : Method ⟨.termination,0⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact funext fun i => h.1 i

def SetoffAmount_barred : Method ⟨.termination,4⟩ := by
  rintro ⟨P,eq,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def SetoffAmount_assignment : Method ⟨.termination,5⟩ := by
  rintro ⟨P,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  have e := h.1.2.1
  rw [h.1.1] at e
  exact pair h.1.1 (show y.2 = a.history.holderBefore - a.history.applied by omega)

def BondConfusion_bond : Method ⟨.termination,6⟩ := by
  rintro ⟨P,eq,_⟩ a
  apply Subtype.mk
  intro y h
  exact readOk h.1.1

def ForgivenessConsent_release : Method ⟨.termination,8⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def AlternativePerformance_alternative : Method ⟨.termination,9⟩ := by
  rintro ⟨P,eq,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2

def PersonalLiquidation_joint_termination : Method ⟨.termination,11⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def Recipe (p : Paragraph) :=
  ∀ args : (entry p).schema.Parameters, ∀ a,
    {x : Option (instanceAt p args).Outcome //
     (instanceAt p args).model.admissible a →
       ∃ y, x = some y ∧ Witness (instanceAt p args).model a y}

def lift {p : Paragraph} (f : Method p) : Recipe p := by
  intro args a
  refine ⟨(f args a).val,fun valid => ?_⟩
  obtain ⟨y,w⟩ := (instanceAt p args).registered.realizable (entry p).proved a valid
  exact ⟨y,((f args a).property y w).symm,w⟩

def posting : Recipe ⟨.termination,3⟩ := by
  rintro ⟨P,eq,_⟩ a
  refine ⟨(Setoff.evaluate a.history.1 a.history.2 a.knownThrough).toOption,?_⟩
  rintro ⟨v,h⟩
  exact ⟨v,(readOk h).symm,SetoffPostingConsistency.posting_witness a h⟩

def consent : Recipe ⟨.termination,7⟩ := by
  rintro ⟨P,eq,_⟩ a
  refine ⟨some (fun s => a.history.continues s a.knownThrough),fun _ => ⟨_,rfl,?_,?_⟩⟩
  · exact fun s g => NovationConsentConsistency.third_party _ _ _ g
  exact fun _ _ _ h => h.2

end Obligations.Audit.BookDerive
