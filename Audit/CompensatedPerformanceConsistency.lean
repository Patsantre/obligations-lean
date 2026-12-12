import Obligations.PerformanceAfterLiability
import Obligations.Consistency

namespace Obligations.Audit.CompensatedPerformanceConsistency
open Damages PerformanceAfterLiability Consistency
open Surety (Moment)

variable [DecidableEq K] [DecidableEq P]

private def supported (m : Matter K P A) (cut known : Moment) : Prop :=
  known.before cut = false ∧ m.file.completeThrough.before cut = false ∧ m.performance.asOf = cut.day ∧
  (m.file.ref = m.breach.ref ∧ m.contract = m.file.ref.contract ∧
    m.file.ref.debtor = m.performance.obligation.duty.debtor ∧
    m.file.ref.creditor = m.performance.obligation.duty.creditor) ∧
  cut.before m.file.ref.occurred = false ∧ m.ending = none ∧ m.refusal = none ∧ m.substitute = none ∧
  m.special = none ∧ m.understood.atTime known = some true ∧
  (m.failure = .total → m.file.ref.duty = m.principalDuty ∧ m.coversPerformance = .decided true known ∧
    m.coverageFrom = some cut ∧ (∃ rows, m.file.entries cut known compensationCredit = .ok rows ∧
      rows.any (·.amount > 0) = true) ∧
    m.file.receipts.any (fun r => r.ref == m.file.ref && !cut.before r.when && r.amount > 0 &&
      compensationCredit r.credit) = true ∧
    (∀ p ∈ m.file.receipts, ∀ q ∈ m.file.receipts, q.ref = p.ref → q.id = p.id → q = p) ∧
    ∃ fine loss, 0 < fine+loss ∧
      m.compensationBalances {m.file with receipts := []} cut known = .ok (.payable (.ok fine) (.ok loss)) ∧
      m.compensationBalances m.file cut known = .ok (.payable (.ok 0) (.ok 0)))

private def outcome (failure : Failure) : Status :=
  match failure with | .improper => .retained | .total => .released .compensation

theorem status_result (m : Matter K P A) (cut known : Moment) (valid : supported m cut known) :
    m.status cut known = .ok (outcome m.failure) := by
  obtain ⟨clock,complete,day,identity,started,ending,refusal,substitute,special,understood,settled⟩ := valid
  have status := m.status_of_compensation cut known clock day identity started ending refusal substitute
  cases failure : m.failure with
  | improper =>
    exact status none (m.improper_keeps cut known clock complete special failure understood)
  | total =>
    obtain ⟨same,cover,fromDate,⟨rows,checked,paid⟩,observed,unique,fine,loss,positive,gross,net⟩ := settled failure
    exact status (some .compensation) (m.total_satisfied cut known clock complete special failure same understood
      cover fromDate started rows checked paid observed unique fine loss positive gross net)

inductive Finding (K : Type) where
  | status (v : Except (PerformanceAfterLiability.Issue K) Status)
  | mayDemand
  | barred

def model (K P A : Type) [DecidableEq K] [DecidableEq P] :
    Model (Matter K P A) Unit Unit (P × P × Content A) (Finding K) (Status × (P × P × Content A → Prop)) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o.1 = outcome a.history.failure ∧
    ∀ q, o.2 q ↔ a.history.failure = .improper ∧ a.history.performance.MayDemandInKind q.1 q.2.1 q.2.2
  derives a _ q f := let m := a.history
    match f with
    | .status v => v = m.status a.cut a.knownThrough
    | .mayDemand => m.MayDemand a.cut a.knownThrough q.1 q.2.1 q.2.2
    | .barred => ¬m.MayDemand a.cut a.knownThrough q.1 q.2.1 q.2.2
  satisfies o q f := match f with
    | .status v => v = .ok o.1
    | .mayDemand => o.2 q
    | .barred => ¬o.2 q
  gap _ _ := False

theorem performance_realizable : JointlyRealizable (model K P A) := by
  intro a valid
  let m := a.history
  have computed := status_result a.history a.cut a.knownThrough valid
  refine ⟨(outcome m.failure, fun q => m.MayDemand a.cut a.knownThrough q.1 q.2.1 q.2.2),⟨rfl,?_⟩,?_⟩
  · intro q
    change a.history.MayDemand _ _ _ _ _ ↔ _
    cases mode : a.history.failure <;>
      simp [Matter.MayDemand,computed,mode,outcome,Status.MayDemand]
  · intro _ _ f rule
    cases f with
    | status _ => exact rule.trans computed
    | mayDemand | barred => exact rule

theorem performance_compatible : Compatible (model K P A) := joint_implies_compatible _ performance_realizable

end Obligations.Audit.CompensatedPerformanceConsistency
