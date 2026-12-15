import Audit.BookIntakeTerms
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

def prerequisites (h : PerformerConsistency.History Id Party) (cut known : Moment) : Prop :=
  let x := h.act
  let s := x.service
  known.before cut = false ∧ x.ref.occurred.before x.when = false ∧
  s.ends.any (·.before s.starts) = false ∧ cut.before x.ref.occurred = false ∧
  x.performer ≠ x.ref.debtor ∧ x.performer ≠ x.ref.creditor ∧
  s.contract = x.ref.contract ∧ s.duty = x.ref.duty ∧ s.debtor = x.ref.debtor ∧
  s.performer = x.performer ∧ x.when.before s.starts = false ∧
  s.ends.any (fun last => !x.when.before last) = false ∧
  s.established.atTime known = some true ∧ x.inPerformance.atTime known = some true ∧
  x.causedBreach.atTime known = some true ∧
  match s.role with
  | .employee => True
  | .thirdParty e => e ≠ .absent ∧
    match x.directRule with
    | none => h.direct = none
    | some law => law.ref = x.ref ∧ law.performer = x.performer ∧
      ∃ b, law.applies.atTime known = some b ∧ h.direct = (if b then some law.provision else none)


variable (h : PerformerConsistency.History Id Party) (cut known : Moment)

private instance boolExists (p : Bool → Prop) [Decidable (p true)] [Decidable (p false)] :
    Decidable (∃ b, p b) :=
  decidable_of_iff (p true ∨ p false) (by
    constructor
    · rintro (a|a)
      · exact ⟨true,a⟩
      exact ⟨false,a⟩
    rintro ⟨b,hb⟩
    cases b
    · exact .inr hb
    exact .inl hb)

def actorDecision : Decidable (prerequisites h cut known) := by
  unfold prerequisites
  dsimp only
  cases h.act.service.role
  · exact inferInstance
  cases h.act.directRule <;> exact inferInstance

def actorTest := @decide _ (actorDecision h cut known)

theorem actor_exact : actorTest h cut known = true ↔
    (PerformerConsistency.model Id Party).admissible ⟨h,cut,known,()⟩ :=
  @decide_eq_true_iff _ (actorDecision h cut known)

end Obligations.Audit.BookFill.Intake
