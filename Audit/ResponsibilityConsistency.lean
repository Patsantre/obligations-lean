import Obligations.Responsibility
import Obligations.Consistency

namespace Obligations.Audit.ResponsibilityConsistency
open Damages Responsibility Consistency
open Surety (Moment)

structure History (K P : Type) where
  claim : Responsibility.Case K P
  file : File K P
  incident : Penalty.Incident K P

private def gate (s : Penalty.Liability) : Except (Issue K) Bool :=
  match s with
  | .unknown => .error .liabilityEvidence
  | .excused => .ok false
  | .liable => .ok true

private def admissible (h : History K P) (cut known : Moment) : Prop :=
  h.claim.ref = h.file.ref ∧ h.incident.debtId = h.claim.ref.duty ∧
  h.incident.debtor = h.claim.ref.debtor ∧ h.incident.creditor = h.claim.ref.creditor ∧
  known.before cut = false ∧ h.file.completeThrough.before cut = false ∧
  cut.before h.claim.ref.occurred = false

private def status [DecidableEq K] (h : History K P) (known : Moment) :=
  (h.claim.decide h.claim.ref.occurred known).liability

private def damages [DecidableEq K] [DecidableEq P] (h : History K P) (cut known : Moment) :=
  h.file.actionable (some ⟨h.claim.ref,.episode (status h known)⟩) cut known

private def penalty [DecidableEq K] [DecidableEq P] (h : History K P) (known : Moment) := do
  let i ← h.claim.incident h.claim.ref h.incident known
  return i.responsibleOn h.claim.ref.occurred.day

theorem same_episode [DecidableEq K] [DecidableEq P] (h : History K P) (cut known : Moment)
    (ok : admissible h cut known) :
    damages h cut known = gate (status h known) ∧ penalty h known = .ok (status h known) := by
  obtain ⟨ref,duty,debtor,creditor,dated,complete,started⟩ := ok
  constructor
  · cases e : status h known <;>
      simp [damages,e,File.actionable,dated,complete,← ref,started,Breach.liability,gate] <;> rfl
  · simp [penalty,Responsibility.Case.incident,duty,debtor,creditor,status]
    rfl

inductive Finding (K : Type) where
  | damages (v : Except (Issue K) Bool)
  | penalty (v : Except (Issue K) Penalty.Liability)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Unit (Finding K) Penalty.Liability where
  admissible a := admissible a.history a.cut a.knownThrough
  possible a o := o = status a.history a.knownThrough
  derives a _ _ f := match f with
    | .damages v => v = damages a.history a.cut a.knownThrough
    | .penalty v => v = penalty a.history a.knownThrough
  satisfies o _ f := match f with
    | .damages v => v = gate o
    | .penalty v => v = .ok o
  gap _ _ := False

theorem episode_realizable [DecidableEq K] [DecidableEq P] : JointlyRealizable (model K P) := by
  intro a ok
  obtain ⟨d,p⟩ := same_episode a.history a.cut a.knownThrough ok
  refine ⟨_,rfl,?_⟩
  intro _ _ f law
  cases f with
  | damages _ => exact law.trans d
  | penalty _ => exact law.trans p

end Obligations.Audit.ResponsibilityConsistency
