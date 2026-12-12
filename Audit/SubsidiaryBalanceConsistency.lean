import Obligations.SubsidiaryClaim
import Obligations.Consistency

namespace Obligations.Audit.SubsidiaryBalanceConsistency
open Subsidiary Consistency
open Surety (Moment)

structure History (K P : Type) where
  book : Case K P
  payments : List (Payment K P)
  called : Nat
  accessible : Nat
  statutoryAmount : Nat

variable [DecidableEq K] [DecidableEq P]

private def principal (h : History K P) (cut : Moment) :=
  let due := h.book.ledger.outstanding h.payments cut
  due.hi - due.lo

private def supported (h : History K P) (cut known : Moment) : Prop :=
  let c := h.book
  c.ledger.rows cut known = .ok h.payments ∧ c.completeThrough.before cut = false ∧
  c.basis.id = c.ledger.ref.basis ∧ cut.before c.effective = false ∧
  established c.applies known c.basis.id = .ok true ∧
  (∀ f, c.procedure = .shortfall f ∨ c.procedure = .replaces f → f.atTime cut known = .ok h.statutoryAmount) ∧
  ((∀ f, c.procedure ≠ .replaces f) →
    c.demandedPortion h.payments (c.ledger.outstanding h.payments cut) cut known = .ok h.called ∧
    c.direct h.payments cut known = .ok h.accessible)

private def expected (h : History K P) (cut : Moment) : Position :=
  let due := principal h cut
  let opened := min due h.called
  let direct := min opened h.accessible
  match h.book.procedure with
  | .common => ⟨due,opened,direct,opened-direct⟩
  | .shortfall _ => ⟨due,opened,direct,min (opened-direct) h.statutoryAmount⟩
  | .replaces _ =>
    let amount := min h.statutoryAmount due
    ⟨due,amount,0,amount⟩

theorem position_result (h : History K P) (cut known : Moment) (valid : supported h cut known) :
    h.book.position cut known = .ok (expected h cut) := by
  obtain ⟨rows,complete,basis,effective,applies,statute,general⟩ := valid
  rw [basis] at applies
  let due := principal h cut
  have bal : (h.book.ledger.outstanding h.payments cut).hi - (h.book.ledger.outstanding h.payments cut).lo = due := rfl
  cases procedure : h.book.procedure with
  | replaces f =>
    have special := statute f (Or.inr procedure)
    by_cases zero : due = 0 <;>
      simp [Case.position,expected,rows,complete,basis,effective,applies,procedure,special,bal,
        ← show due = principal h cut from rfl,zero,pure,Except.pure,bind,Except.bind]
  | common | shortfall _ =>
    all_goals
      have ⟨calls,access⟩ := general (by intro f; simp [procedure])
      by_cases zero : due = 0
      · simp [Case.position,expected,rows,complete,basis,bal,← show due = principal h cut from rfl,
          procedure,zero,pure,Except.pure,bind,Except.bind]
      · by_cases opened : min due h.called = 0
        all_goals
          first | rename_i f; have special := statute f (Or.inl procedure) | skip
          simp_all [Case.position,expected,← show due = principal h cut from rfl,
            pure,Except.pure,bind,Except.bind]
          try (split <;> simp_all <;> omega)

inductive Finding (K P A : Type) where
  | accounting (value : Except (Issue K) Position)
  | duties (value : Except (Issue K) (Option (Obligation P A) × Option (Obligation P A)))

def model (K P A : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit (K → Nat → A) (Finding K P A) (Position × Ref K P) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o = (expected a.history a.cut,a.history.book.ledger.ref) ∧
    o.1.againstAdditional + o.1.direct ≤ o.1.opened ∧ o.1.opened ≤ o.1.primary
  derives a _ pay f := match f with
    | .accounting v => v = a.history.book.position a.cut a.knownThrough
    | .duties v => v = a.history.book.duties a.cut a.knownThrough pay
  satisfies o pay f := match f with
    | .accounting v => v = .ok o.1
    | .duties v => v = .ok (Money.paymentDuty o.2.principal o.2.creditor (pay o.2.currency) o.1.primary,
        Money.paymentDuty o.2.additional o.2.creditor (pay o.2.currency) o.1.againstAdditional)
  gap _ _ := False

theorem subsidiary_realizable : JointlyRealizable (model K P A) := by
  intro a valid
  have computed := position_result _ _ _ valid
  refine ⟨(_, _),⟨rfl,?_⟩,?_⟩
  · cases h : a.history.book.procedure <;> simp [expected,h] <;> omega
  · intro _ pay f rule
    cases f with
    | accounting _ => exact rule.trans computed
    | duties _ => rw [rule,Case.duties,computed]; rfl

theorem subsidiary_compatible : Compatible (model K P A) := joint_implies_compatible _ subsidiary_realizable

end Obligations.Audit.SubsidiaryBalanceConsistency
