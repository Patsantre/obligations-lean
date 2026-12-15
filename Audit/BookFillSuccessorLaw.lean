import Audit.BookFillSuccessorItems
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (b : Nat) (d : Surety.Distribution)
variable (m : Resale Id Party) (onDay : Nat) (cut : Moment) (r : Profile)

theorem finance_exact (positive : p.suretyPayment.amount ≠ 0) (cap : b ≤ principal p)
    (v : SuccessorValue Id Party .payment) :
    Witness StatutoryFundingConsistency.model (financed p b m) v ↔ v = fundedValue p b := by
  have valid : StatutoryFundingConsistency.model.admissible (financed p b m) :=
    ⟨by change (whenPaid p).before (whenPaid p) = false; simp [whenPaid,Moment.before],positive⟩
  have det {w} (h : Witness StatutoryFundingConsistency.model (financed p b m) w) :
      w = fundedValue p b := by
    let n := min p.suretyPayment.amount b
    apply (h.1.1 (n,principal p - n)).mpr
    exact ⟨n,rfl,Nat.min_le_left _ _,by dsimp [financed,n]; omega,Nat.le_refl _,.inl rfl⟩
  obtain ⟨w,h⟩ := StatutoryFundingConsistency.funding_realizable _ valid
  exact ⟨det,fun e => (e.trans (det h).symm).symm ▸ h⟩

theorem assignment_valid (ok : ResaleOK p d m onDay cut) :
    ClaimTransferConsistency.model.admissible (assigned p d m) :=
  ⟨⟨rfl,ok.distinct,ok.external,ok.separate,ok.positive,ok.portion⟩,
    by simp [assigned,Moment.before]⟩

theorem assignment_exact (ok : ResaleOK p d m onDay cut) (v : ClaimTransferConsistency.Result Party) :
    Witness ClaimTransferConsistency.model (assigned p d m) v ↔ v = assignedValue d m := by
  rw [ClaimTransferConsistency.opening_witness _ (assignment_valid p d m onDay cut ok) rfl]
  rfl

theorem letter_exact (v : ClaimTransfer.Advice Id Party) :
    Witness AssignmentNoticeConsistency.model (letter p m) v ↔ v = notifiedValue p m := by
  have valid : AssignmentNoticeConsistency.model.admissible (letter p m) :=
    ⟨rfl,fun _ e => by cases e⟩
  have det {w} (h : Witness AssignmentNoticeConsistency.model (letter p m) w) :
      w = notifiedValue p m := by
    have e := h.1
    cases m with
    | mk _ _ _ _ _ _ _ proof _ _ _ => cases proof <;> exact e
  obtain ⟨w,h⟩ := AssignmentNoticeConsistency.notice_realizable _ valid
  exact ⟨det,fun e => (e.trans (det h).symm).symm ▸ h⟩

theorem objection_valid : TransferredDefenceConsistency.model.admissible (objection m cut) := by
  intro t e
  simp [objection] at e
  simp [objection,e]

theorem defence_exact (v : SuccessorValue Id Party .defence) :
    Witness TransferredDefenceConsistency.model (objection m cut) v ↔ v = defenceValue m cut := by
  have det {w} (h : Witness TransferredDefenceConsistency.model (objection m cut) w) :
      w = defenceValue m cut := by
    exact (show defenceValue m cut = w from h.2 () () (.answer _) rfl).symm
  obtain ⟨w,h⟩ := TransferredDefenceConsistency.defence_realizable _ (objection_valid m cut)
  exact ⟨det,fun e => (e.trans (det h).symm).symm ▸ h⟩

theorem iv_ready (ok : ResaleOK p d m onDay cut) :
    ready (financeItem p b m V) terms xs r ∧ ready (resaleItem p d m V) terms xs r ∧
    ready (letterItem p m V) terms xs r ∧ ready (defenceItem m cut V) terms xs r := by
  refine ⟨⟨⟨?_,ok.cash⟩,?_⟩,⟨assignment_valid p d m onDay cut ok,?_⟩,
    ⟨⟨rfl,fun _ e => by cases e⟩,?_⟩,⟨objection_valid m cut,?_⟩⟩
  · change (whenPaid p).before (whenPaid p) = false
    simp [whenPaid,Moment.before]
  all_goals intro u v _ _ eq; change u = v at eq; rw [eq]

end Obligations.Audit.BookFill
