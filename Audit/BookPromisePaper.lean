import Audit.BookPromiseUnique
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

variable [DecidableEq P]

def independent (d : Document K P) :=
  ∃ t, d.review = .ok (.independent t)

def complete (d : Document K P) :=
  d.issuerKind ≠ .other ∧ d.writing.medium ≠ .oral ∧ d.writing.reliableTerms = true ∧
  ∃ g p b, d.guarantor = some g ∧ d.writing.authenticatedIssuer = some g ∧
    d.principal = some p ∧ d.beneficiary = some b ∧
    g ≠ p ∧ g ≠ b ∧ p ≠ b ∧ d.issueDate.isSome = true ∧
    d.secured.isSome = true ∧ d.quantity.isSome = true ∧
    d.validity.isSome = true ∧ d.callEvent.isSome = true

theorem other (d : Document K P) (h : d.issuerKind = .other) :
    d.review = .ok (.suretyRules d) := by
  unfold Document.review
  cases b : d.beneficiary <;> simp [h,Issuer.independentKind,Option.any,Option.orElse,bind,Except.bind,
    pure,Except.pure] <;> cases d <;> simp_all

theorem writing (d : Document K P) (h : d.issuerKind ≠ .other)
    (bad : d.writing.medium = .oral ∨ d.writing.reliableTerms = false) :
    d.review = .error .writing := by
  unfold Document.review
  cases d.beneficiary <;> cases e : d.issuerKind <;>
    simp [e,Issuer.independentKind,Option.any,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at * <;>
    intro h1 h2 <;> simp_all

end Obligations.Audit.BookPromise
