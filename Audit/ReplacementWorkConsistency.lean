import Obligations.PerformanceAtDebtorExpense
import Obligations.Consistency

namespace Obligations.Audit.ReplacementWorkConsistency
open Damages AtDebtorExpense Consistency

variable [DecidableEq K] [DecidableEq P]

private def expected (x : Replacement K P) : Position :=
  ⟨x.lot.units,⟨0,x.units⟩,x.feeDue,x.saving,if x.feeDue > 0 then some x.ordered else none⟩

inductive Finding (K : Type) where
  | accounting (value : Except (SourceIssue K) Position)
  | arrange (value : Except (SourceIssue K) Bool)
  | expense (amount : Nat)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (Replacement K P) Unit Unit Nat (Finding K) Position where
  admissible a := a.history.supported ∧ a.cut = a.history.ordered ∧ a.knownThrough.before a.cut = false
  possible a out := let x := a.history
    out = expected x ∧ out.available + x.units = x.lot.units ∧
    out.additionalCost + min out.saved out.necessaryCosts = x.feeDue ∧
    (x.incurred = false → out.additionalCost = 0)
  derives a _ n f := let x := a.history
    let report := x.book.position x.breach x.lot (fun _ => .ok x.lot.units) a.cut a.knownThrough
    match f with
    | .accounting v => v = report
    | .arrange v => v = x.book.mayArrange x.breach x.lot (fun _ => .ok x.lot.units) (x.proposal n) a.cut a.knownThrough
    | .expense v => ∃ p, report = .ok p ∧ v = p.additionalCost
  satisfies o n f := match f with
    | .accounting v => v = .ok o
    | .arrange v => v = .ok (decide (0 < n ∧ n ≤ o.available))
    | .expense v => v = o.additionalCost
  gap _ _ := False

theorem work_realizable : JointlyRealizable (model K P) := by
  intro a valid
  let x := a.history
  obtain ⟨supported,cut,clock⟩ := valid
  rw [cut] at clock
  have units : x.units ≤ x.lot.units := supported.2.2.2.2.2.1
  have report := x.position a.knownThrough clock supported
  refine ⟨expected x,⟨rfl,?_,?_,?_⟩,?_⟩
  · change (x.lot.units - (0+x.units)) + x.units = x.lot.units
    omega
  · change x.feeDue - x.saving + min x.saving x.feeDue = x.feeDue
    omega
  · intro projected
    change x.feeDue - x.saving = 0
    simp [Replacement.feeDue,show x.incurred = false from projected]
  · intro _ n f rule
    cases f with
    | accounting _ => exact rule.trans (cut ▸ report)
    | expense _ =>
      obtain ⟨p,found,rfl⟩ := rule
      rw [cut] at found
      have eq := Except.ok.inj (found.symm.trans report)
      exact congrArg Position.additionalCost eq
    | arrange v =>
      rw [rule,cut,x.canArrange _ clock supported]
      change Except.ok (ε := SourceIssue K) (decide (0 < n ∧ n+x.units ≤ x.lot.units)) =
        .ok (decide (0 < n ∧ n ≤ x.lot.units - (0+x.units)))
      congr 2
      apply propext
      omega

theorem work_compatible : Compatible (model K P) := joint_implies_compatible _ work_realizable

end Obligations.Audit.ReplacementWorkConsistency
