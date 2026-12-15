import Audit.BookBank
namespace Obligations.Audit.BookBank
open Consistency Composition IndependentGuarantee
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (l : Ledger P)

def outstanding (posted : Bool) := if posted then residual l else charged l

def duty (posted : Bool) :=
  Money.paymentDuty l.contract.bank l.beneficiary (Transfer.mk (.money "RUB")) (outstanding l posted)

def scheduled (posted : Bool) :=
  let paid := if posted then l.contract.paid else 0
  netExposure (limit l) paid paid l.contract.requested

theorem single_credit (posted : Bool) :
    (scheduled l posted).onDemand = outstanding l posted := by
  cases posted <;> simp [scheduled,netExposure,outstanding,residual,charged,credit] <;> omega

def demanded (posted : Bool) :=
  Witness IndependentGuaranteeConsistency.guaranteeModel (demandCase l posted)
    (some (limit l),.ok (duty l posted))

theorem demand_read (posted : Bool)
    (checked : exposure l posted = .ok (some (scheduled l posted))) : demanded l posted := by
  obtain ⟨⟨amount,claim⟩,w⟩ := IndependentGuaranteeConsistency.guarantee_realizable
    (demandCase l posted) (by change (cut l).before (cut l) = false; simp [Moment.before])
  have eq : amount = some (limit l) := w.1.1.trans (limit_read l posted)
  have read : claim = (terms l).claim (book l posted) (ask l) (cut l).day := w.1.2
  have final : claim = .ok (duty l posted) := by
    unfold exposure at checked
    rw [read,Terms.claim,checked]
    simp only [bind,Except.bind,pure,Except.pure,single_credit]
    rfl
  rw [eq,final] at w
  exact w

def reimbursement :=
  Witness GuaranteeCoverConsistency.model (coverCase l) (parts l,borne l) ∧
  reimburse l + borne l = l.contract.paid ∧
  credit l + residual l = charged l ∧
  credit l + (l.contract.paid - credit l) = l.contract.paid ∧
  (parts l).proper = l.contract.rules.proper.amount (credit l) ∧
  (parts l).byAgreement + (parts l).byConsent =
    max (parts l).byAgreement (min l.contract.paid l.contract.consent - credit l)

theorem covered : reimbursement l := by
  obtain ⟨⟨p,n⟩,w⟩ := GuaranteeCoverConsistency.cover_realizable (coverCase l) trivial
  have eq : p = parts l := (GuaranteeCoverConsistency.split_iff _ _).mp w.1.1
  subst p
  have kept : reimburse l + n = l.contract.paid := w.1.2
  have amount : n = borne l := by unfold borne; omega
  subst n
  exact ⟨w,kept,by unfold residual credit; omega,by unfold credit; omega,w.1.1.1,w.1.1.2.2⟩

theorem linked_bound (linked : l.contract.linked = true) :
    residual l + credit l ≤ l.balance := by
  simp [residual,credit,charged,limit,linked]
  omega

theorem fixed_independent (fixed : l.contract.linked = false) (other : Nat) :
    ∀ posted, duty {l with balance := other} posted = duty l posted := by
  intro posted
  simp [duty,outstanding,residual,credit,charged,limit,fixed]

end Obligations.Audit.BookBank
