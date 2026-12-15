import Audit.BookDerivePrincipal
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

theorem two {A B C : Type} (f : A → B → C)
    {a a' b b'} (x : a = a') (y : b = b') : f a b = f a' b' := by rw [x,y]

theorem three {A B C D : Type} (f : A → B → C → D)
    {a a' b b' c c'} (x : a = a') (y : b = b') (z : c = c') :
    f a b c = f a' b' c' := by rw [x,y,z]

def PersonalDefence_personalDefence : Method ⟨.notion,0⟩ := by
  rintro ⟨Party,Act,eq,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact funext fun i => propext (h.1 i)

def InKind_court : Method ⟨.notion,5⟩ := by
  rintro ⟨Party,Act,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.2 .record () _ rfl

def EarlyPerformance_early : Method ⟨.performance,8⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  cases y
  exact three EarlyPerformanceConsistency.Outcome.mk
    (h.2 () .timing (.timing _) rfl).symm (h.2 () .repeatedDemand (.answer _) rfl).symm
    (h.2 () .reviewRefusal (.answer _) rfl).symm

def Wire_bank : Method ⟨.performance,9⟩ := by
  rintro ⟨K,P,I,B,L,s,eq,eq_1,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  cases y
  have e := h.1.2.2
  rw [h.1.2.1] at e
  exact three WireConsistency.Outcome.mk h.1.1 h.1.2.1 e

def Currency_currency : Method ⟨.performance,10⟩ := by
  rintro ⟨P,I,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  have e := h.1.2.2.2
  rw [h.1.2.2.1] at e
  exact pair h.1.1 (pair h.1.2.1 (two CurrencyConsistency.Outcome.mk h.1.2.2.1 e))

def UseInterest_period : Method ⟨.performance,11⟩ := by
  rintro ⟨K,P,I,s,eq,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact h.1.1

def Maintenance_maintenance : Method ⟨.performance,12⟩ := by
  rintro ⟨P,B,L,eq,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact three MaintenanceConsistency.Outcome.mk h.1.1 h.1.2.1 (funext fun s => h.1.2.2 s)

def Plural_several : Method ⟨.performance,17⟩ := by
  rintro ⟨n,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact funext fun i => h.1.2 i

def Plural_solidary : Method ⟨.performance,18⟩ := by
  rintro ⟨n,_⟩ a
  apply Subtype.mk
  intro y h
  have e := h.1.2.2
  rw [h.1.2.1] at e
  exact congrArg some (two PluralConsistency.Outcome.mk h.1.2.1
    (funext fun i => funext fun n => propext (e i n)))

def Recourse_recourse : Method ⟨.performance,21⟩ := by
  rintro ⟨P,n,face,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact congrArg4 RecourseConsistency.Outcome.mk h.1.1 h.1.2.1 h.1.2.2.1 (funext fun i => h.1.2.2.2.1 i)

def SolidaryCreditor_creditors : Method ⟨.performance,22⟩ := by
  rintro ⟨P,eq,n,face,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact two SolidaryCreditorConsistency.Outcome.mk (h.2 () a.history.recipient (.route _) rfl).symm (h.2 () a.history.recipient (.balance _) rfl).symm

def Conditional_conditional : Method ⟨.performance,24⟩ := by
  rintro _ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact pair (h.2 () () (.status _) rfl).symm h.1.1

def Reciprocal_reciprocal : Method ⟨.performance,25⟩ := by
  rintro ⟨P,A,_⟩ a
  apply Subtype.mk
  intro y h
  apply congrArg some
  exact funext fun i => propext (h.1 i)

end Obligations.Audit.BookDerive
