import Audit.BookVersionsCatalogTests
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


def accepts {E A : Type} (x : Except E A) (f : A → Bool) :=
  match x with
  | .error _ => false
  | .ok v => f v

theorem accepts_iff {E A : Type} (x : Except E A) (f : A → Bool) :
    accepts x f = true ↔ ∃ v, x = .ok v ∧ f v = true := by
  cases x <;> simp [accepts]

open ClaimTransfer Formality Priority

def risk (a : Assessment (AssignmentRiskConsistency.History Id Party Unit) Unit) :=
  let h := a.history
  accepts ((Order.mk (some h.first) h.laterGrants).paymentRisk h.right h.assignor h.payment
    a.cut h.facts h.complete a.knownThrough) Option.isSome

theorem risk_exact (a : Assessment (AssignmentRiskConsistency.History Id Party Unit) Unit) :
    risk a = true ↔ (AssignmentRiskConsistency.model Id Party Unit).admissible a := by
  rw [risk,accepts_iff]
  constructor
  · rintro ⟨_|v,h,ok⟩
    · contradiction
    exact AssignmentRiskConsistency.admissible_of_result _ _ _ _ h
  intro valid
  exact ⟨_,AssignmentRiskConsistency.payment_risk _ _ _ valid,rfl⟩

abbrev Registry (Id Party : Type) := CessionRegistrationConsistency.History Id Party Unit

def relevant (h : Registry Id Party) (e : RegistryEntry Id Party) : Bool :=
  e.ref.covers h.facts.source h.ledger.proposal && e.registry == h.registry &&
    e.kind == .registered && !h.third.acquired.before e.time

def registration (h : Registry Id Party) (known : Moment) :=
  decide (h.facts.publicity = .ordinary ∧ h.facts.originalRegistry = some h.registry ∧
    h.third.right = h.ledger.claim.id ∧ h.third.purchaser ≠ h.ledger.proposal.move.fromParty ∧
    h.third.purchaser ≠ h.ledger.proposal.move.toParty ∧ h.third.purchaser ≠ h.ledger.claim.debtor ∧
    h.third.acquired.before h.ledger.proposal.move.effective = false) &&
  h.facts.entries.all (fun e => decide (relevant h e = true → e.time.before h.facts.agreed = false)) &&
  accepts (h.facts.fileThrough h.third.contract h.ledger h.third.acquired known)
    (fun doc => accepts doc.onTransfer (fun state => state.finding.passes))

theorem registration_exact (a : Assessment (Registry Id Party) Unit) :
    registration a.history a.knownThrough = true ↔ CessionRegistrationConsistency.model.admissible a := by
  simp only [registration,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,accepts_iff,and_assoc]
  constructor
  · rintro ⟨p,q,r,s,t,u,v,w,doc,h,state,e,y⟩
    exact ⟨p,q,r,s,t,u,v,w,doc,state,h,e,y⟩
  rintro ⟨p,q,r,s,t,u,v,w,doc,state,h,e,y⟩
  exact ⟨p,q,r,s,t,u,v,w,doc,h,state,e,y⟩

end Obligations.Audit.BookFill.Intake
