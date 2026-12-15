import Audit.BookDerivePerformance
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

open Intercreditor
def position (s j f : Nat) : Option Position :=
  if h : f ≤ s then some ⟨⟨s,j⟩,f,h⟩ else none

theorem recover (p : Position) {s j f : Nat} (a : p.claims.senior = s)
    (b : p.claims.junior = j) (c : p.stillToForward = f) : some p = position s j f := by
  subst s; subst j; subst f
  simp [position,p.covered]

def allocation : Method ⟨.performance,1⟩ := by
  intro _ a
  apply Subtype.mk
  intro y h
  exact recover y (h.2 () .senior _ rfl) (h.2 () .junior _ rfl) (h.2 () .forward _ rfl)

def costs : Method ⟨.performance,2⟩ := by
  intro _ a
  let t := a.history.transfer
  refine ⟨some ⟨t.debited,t.senderBankFee,a.history.debt.settle t.receivedBySeller a.history.order⟩,?_⟩
  rintro ⟨_,_,⟨⟨_,_,_,_⟩,_⟩⟩ w
  apply congrArg some
  congr 3
  · exact (w.2 () .debit _ rfl).symm
  · exact (w.2 () .fee _ rfl).symm
  · exact (w.2 () (.remaining .costs) _ rfl).symm
  · exact (w.2 () (.remaining .useInterest) _ rfl).symm
  · exact (w.2 () (.remaining .principal) _ rfl).symm
  · exact (w.2 () .delayInterest _ rfl).symm
  exact (w.2 () .surplus _ rfl).symm

def exercise : Method ⟨.performance,3⟩ := by
  rintro ⟨P,A,_⟩ a
  apply Subtype.mk
  intro y w
  have fee : y.incurred = UnilateralConsistency.assessedFee a.history a.cut.day a.reading := by
    cases h : UnilateralConsistency.assessedFee a.history a.cut.day a.reading with
    | some n => exact w.2 () .payment (.fee n) h
    | none =>
      apply w.1.2.2.1.mpr
      rw [← w.2 () .exercise (.effect _) rfl]
      cases hr : a.reading <;> simp [UnilateralConsistency.assessedFee,hr,and_assoc] at h ⊢
      exact h
  exact congrArg some (two UnilateralConsistency.Outcome.mk
    (w.2 () .exercise (.effect _) rfl).symm fee)

def deposit : Method ⟨.performance,23⟩ := by
  rintro ⟨P,I,venue,lodged,_⟩ a
  apply Subtype.mk
  intro y w
  exact congrArg some (congrArg4 DepositConsistency.Outcome.mk w.1.1 w.1.2.1
    (w.2 () () (.timely _) rfl).symm w.1.2.2.2.2)

end Obligations.Audit.BookDerive
