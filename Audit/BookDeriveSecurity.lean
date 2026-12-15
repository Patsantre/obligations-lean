import Audit.BookDerivePayment
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

theorem congrArg4 {A B C D E : Type} (f : A → B → C → D → E)
    {a a' b b' c c' d d'} (x : a = a') (y : b = b') (z : c = c') (w : d = d') :
    f a b c d = f a' b' c' d' := by rw [x,y,z,w]

theorem remaining {a b c : Nat} (e : a+b=c) : b = c-a := by omega

def Penalty_penalty : Method ⟨.security,1⟩ := by
  rintro ⟨K,eq,P,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def Surety_surety : Method ⟨.security,5⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  cases y
  exact congrArg4 SuretyConsistency.Outcome.mk (propext h.1.1) h.1.2.1 h.1.2.2.1
    (h.2 () (a.history.hearing.debtorPosition,false) (.amount _) rfl).symm

def Surety_repeat : Method ⟨.security,10⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact (h.2 () () (.allocation _) rfl).symm

def IndependentGuarantee_guarantee : Method ⟨.security,12⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2

def IndependentGuarantee_revision : Method ⟨.security,14⟩ := by
  rintro ⟨K,P,eq,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair h.1.1 h.1.2

def IndependentGuarantee_Assignment_assignment : Method ⟨.security,15⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact (h.2 () () (.assessment _) rfl).symm

def GuaranteePacket_packet : Method ⟨.security,17⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair (h.2 () () (.presentation _) rfl) (h.2 () () (.review _) rfl)

def GuaranteeResponse_hold : Method ⟨.security,20⟩ := by
  rintro ⟨K,P,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.2 () () (.recorded _) rfl

def GuaranteeTermination_termination : Method ⟨.security,22⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  have both := h.2 () () (.computed _ _) ⟨rfl,rfl⟩
  exact congrArg some (pair both.1 both.2)

def GuaranteeCover_cover : Method ⟨.security,23⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  have first := (h.2 () () (.recorded _) rfl).symm
  have total := h.1.2
  rw [first] at total
  exact congrArg some (pair first (remaining total))

def SecurityFund_credit : Method ⟨.security,26⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact (h.2 () () (.posted _) rfl).symm

end Obligations.Audit.BookDerive
