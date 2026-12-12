import Obligations.PenaltyRecovery
import Obligations.Consistency

namespace Obligations.Audit.OffsetDamagesConsistency
open Damages PenaltyRecovery Consistency
open Surety (Moment)

structure History (K P : Type) where
  file : File K P
  sanction : Nat
  loss : Loss
  restored : List (Receipt K P)
  penalties : List (Receipt K P)
  damages : List (Receipt K P)

variable [DecidableEq K] [DecidableEq P]

private def supported (h : History K P) (cut known : Moment) : Prop :=
  let f := h.file
  f.limit = .full ∧ f.limitTerms = none ∧
  f.entries cut known (fun c => c matches .restored _) = .ok h.restored ∧
  f.entries cut known (· == .paidPenalty) = .ok h.penalties ∧
  f.entries cut known (· == .paidDamages) = .ok h.damages ∧
  f.assessLoss h.restored cut known = .ok h.loss

private def remaining (h : History K P) : Nat × Nat :=
  let paidP := sumCredits h.penalties .paidPenalty
  let paidD := sumCredits h.damages .paidDamages
  let extra := h.loss.net - h.sanction
  (h.sanction-paidP-(paidD-extra),extra-paidD-(paidP-h.sanction))

private theorem total (h : History K P) :
    (remaining h).1 + (remaining h).2 =
      max h.sanction h.loss.net - (sumCredits h.penalties .paidPenalty + sumCredits h.damages .paidDamages) := by
  simp only [remaining]
  omega

inductive Finding (K : Type) where
  | sanction (v : Except (Issue K) Nat)
  | damages (v : Except (Issue K) Nat)
  | combined (amount : Nat)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Unit (Finding K) (Nat × Nat) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := let h := a.history
    o = remaining h ∧ o.1 + o.2 = max h.sanction h.loss.net -
      (sumCredits h.penalties .paidPenalty + sumCredits h.damages .paidDamages)
  derives a _ _ f := let h := a.history
    let report := settleAmounts h.file (.ok true) .offset (.ok h.sanction) (.ok 0) a.cut a.knownThrough false
    match f with
    | .sanction v => v = report.penalty
    | .damages v => v = report.damages
    | .combined n => n = max h.sanction h.loss.net -
        (sumCredits h.penalties .paidPenalty + sumCredits h.damages .paidDamages)
  satisfies o _ f := match f with
    | .sanction v => v = .ok o.1
    | .damages v => v = .ok o.2
    | .combined n => n = o.1 + o.2
  gap _ _ := False

theorem offset_realizable : JointlyRealizable (model K P) := by
  intro a valid
  let h := a.history
  obtain ⟨full,terms,r,p,d,loss⟩ := valid
  have split := offset_settlement h.file a.cut a.knownThrough h.sanction h.loss _ _ _ full terms r p d loss
  refine ⟨remaining h,⟨rfl,total h⟩,?_⟩
  intro _ _ f law
  cases f with
  | sanction _ => exact law.trans split.1
  | damages _ => exact law.trans split.2
  | combined _ => exact law.trans (total h).symm

theorem offset_compatible : Compatible (model K P) := joint_implies_compatible _ offset_realizable

end Obligations.Audit.OffsetDamagesConsistency
