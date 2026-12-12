import Obligations.GuaranteeCover
import Obligations.Consistency

namespace Obligations.Audit.GuaranteeCoverConsistency
open IndependentGuarantee.Cover Consistency

structure Payment where
  paid : Nat
  conforms : Nat
  consent : Nat
  rules : Rules

private def proper (h : Payment) := min h.paid h.conforms
private def deviation (h : Payment) := h.paid - proper h
private def permitted (h : Payment) := min h.paid h.consent - proper h

/-- Две причины покрытия одного и того же отклонения действуют
в пределах большей из покрытых сумм. -/
def justified (h : Payment) (p : Parts) : Prop :=
  p.proper = h.rules.proper.amount (proper h) ∧
  p.byAgreement = h.rules.irregular.amount (deviation h) ∧
  p.byAgreement + p.byConsent = max p.byAgreement (permitted h)

theorem split_iff (h : Payment) (p : Parts) :
    justified h p ↔ p = h.rules.performance h.paid h.conforms h.consent := by
  cases p
  simp [justified,proper,deviation,permitted,Rules.performance]
  omega

private def total (p : Parts) := p.proper + p.byAgreement + p.byConsent

inductive Finding where
  | recorded (p : Parts)
  | reimbursable (n : Nat)
  | bankBears (n : Nat)

def model : Model Payment Unit Unit Unit Finding (Parts × Nat) where
  admissible _ := True
  possible a o := justified a.history o.1 ∧ total o.1 + o.2 = a.history.paid
  derives a _ _ f := let h := a.history
    match f with
    | .recorded p => p = h.rules.performance h.paid h.conforms h.consent
    | .reimbursable n => n = h.rules.proper.amount (proper h) +
        max (h.rules.irregular.amount (deviation h)) (permitted h)
    | .bankBears n => ∃ p, justified h p ∧ total p + n = h.paid
  satisfies o _ f := match f with
    | .recorded p => p = o.1
    | .reimbursable n => total o.1 = n
    | .bankBears n => o.2 = n
  gap _ _ := False

theorem cover_realizable : JointlyRealizable model := by
  intro a _
  let h := a.history
  let p := h.rules.performance h.paid h.conforms h.consent
  have ok : justified h p := (split_iff _ _).mpr rfl
  have limit : total p ≤ h.paid := performanceWithinPayment _ _ _ _
  refine ⟨(p,h.paid-total p),⟨ok,by change total p + (h.paid-total p) = h.paid; omega⟩,?_⟩
  intro _ _ f rule
  cases f with
  | recorded v => exact rule
  | reimbursable n =>
    obtain ⟨one,two,three⟩ := ok
    change total p = n
    change n = h.rules.proper.amount (proper h) + max (h.rules.irregular.amount (deviation h)) (permitted h) at rule
    unfold total
    omega
  | bankBears n =>
    obtain ⟨v,hv,balance⟩ := rule
    have same : v = p := (split_iff _ _).mp hv
    change total v + n = h.paid at balance
    change h.paid - total p = n
    rw [same] at balance
    omega

theorem cover_compatible : Compatible model := joint_implies_compatible _ cover_realizable

end Obligations.Audit.GuaranteeCoverConsistency
