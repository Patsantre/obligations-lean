import Audit.BookDeriveSuccession
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def FullDamages_damages : Method ⟨.liability,0⟩ := by
  rintro ⟨K,P,eq,eq_1,A,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  have e := h.1.2
  rw [h.1.1] at e
  exact pair h.1.1 (balance e)

def CoverPrice_cover : Method ⟨.liability,1⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def OffsetDamages_offset : Method ⟨.liability,2⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def DefaultInterest_interest : Method ⟨.liability,3⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def CompensatedPerformance_performance : Method ⟨.liability,4⟩ := by
  rintro ⟨K,P,eq,eq_1,A,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 (funext fun q => propext (h.1.2 q))

def ReplacementWork_work : Method ⟨.liability,5⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def IndividualThing_thing : Method ⟨.liability,6⟩ := by
  rintro ⟨K,P,A,eq,eq_1,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 (funext fun b => propext (show y.2 b ↔ b = true ∧ _ from by
    cases b
    · simp [h.1.2.2]
    simpa using h.1.2.1))

def SubsidiaryBalance_subsidiary : Method ⟨.liability,7⟩ := by
  rintro ⟨K,P,eq,eq_1,A,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def LiabilityCap_limit : Method ⟨.liability,8⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2.1

def Responsibility_episode : Method ⟨.liability,9⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def Performer_actor : Method ⟨.liability,10⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def CreditorFault_credit : Method ⟨.liability,12⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2.1

def MutualDelay_delay : Method ⟨.liability,13⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def IndemnityAutonomy_indemnity : Method ⟨.liability,15⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

end Obligations.Audit.BookDerive
