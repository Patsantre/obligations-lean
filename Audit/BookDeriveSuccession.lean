import Audit.BookDeriveMethod
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def ClaimTransfer_transfer : Method ⟨.succession,0⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def AssignmentNotice_notice : Method ⟨.succession,3⟩ := by
  rintro ⟨K,P,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1

def TransferredDefence_defence : Method ⟨.succession,4⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact (h.2 () () (.answer _) rfl).symm

def StatutoryFunding_funding : Method ⟨.succession,5⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact (h.2 (0 : Nat) () (.posted _) rfl).symm

def CessionAdmission_cession : Method ⟨.succession,6⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  refine pair h.1.1 (b := a.history.hasProhibition && !a.history.consented) ?_
  have t := h.1.2
  cases e : y.2 <;> simp [e] at t ⊢ <;> simp_all

def FutureAssignment_future : Method ⟨.succession,7⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def CessionRegistration_registration : Method ⟨.succession,8⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  exact pairOk h.1.1 (h.2 [] () (.purchaser _) rfl)

def AssignmentTurnover_turnover : Method ⟨.succession,9⟩ := by
  rintro ⟨K,P,eq,eq_1,I,A,face,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 (pair h.1.2.1 h.1.2.2.1)

def AssignmentRisk_risk : Method ⟨.succession,10⟩ := by
  rintro ⟨K,P,eq,eq_1,I,_⟩ a
  apply Subtype.mk
  intro y h
  exact readOpt (h.2 () () (.report _) rfl)

def DebtAssumption_transfer : Method ⟨.succession,11⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def AssumedDefence_defence : Method ⟨.succession,12⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2

def AssumedAct_act : Method ⟨.succession,13⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,A,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2.1

def StatutoryDebt_inheritance : Method ⟨.succession,14⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,A,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 (pair h.1.2.1 (funext fun pay => (h.2 [] ((0 : Nat),(0 : Nat),pay) (.balance _) rfl).symm))

def ContractTransfer_contract : Method ⟨.succession,15⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2

end Obligations.Audit.BookDerive
