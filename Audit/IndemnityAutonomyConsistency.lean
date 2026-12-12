import Obligations.Indemnity
import Obligations.Consistency

namespace Obligations.Audit.IndemnityAutonomyConsistency
open Indemnity Consistency
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)

private def revise (c : Case K P) (i n : Evidence) :=
  {c with baseInvalid := i,baseNotConcluded := n}

theorem autonomy [DecidableEq K] [DecidableEq P] (c : Case K P) (i n : Evidence) (cut known : Moment)
    (hi : c.clause.survivesInvalidity = true) (hn : c.clause.survivesNonConclusion = true) :
    (revise c i n).contractAmount cut known = c.contractAmount cut known ∧
    (revise c i n).awarded cut known = c.awarded cut known ∧
    (revise c i n).balance cut known = c.balance cut known := by
  have trigger := autonomousClause c i n cut known hi hn
  have amount : (revise c i n).contractAmount cut known = c.contractAmount cut known := by
    unfold revise Case.contractAmount
    rw [trigger]
    rfl
  have award : (revise c i n).awarded cut known = c.awarded cut known := by
    unfold Case.awarded
    rw [amount]
    rfl
  refine ⟨amount,award,?_⟩
  unfold Case.balance
  rw [award]
  rfl

inductive Stage where | contract | award | balance

private def result [DecidableEq K] [DecidableEq P] (c : Case K P) (cut known : Moment) :
    Stage → Except (Issue K) Nat
  | .contract => c.contractAmount cut known
  | .award => c.awarded cut known
  | .balance => c.balance cut known

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (Case K P) Unit (Evidence × Evidence) Stage (Except (Issue K) Nat)
      (Stage → Except (Issue K) Nat) where
  admissible a := a.history.clause.survivesInvalidity = true ∧ a.history.clause.survivesNonConclusion = true
  possible a o := o = result a.history a.cut a.knownThrough
  derives a e s v := v = result (revise a.history e.1 e.2) a.cut a.knownThrough s
  satisfies o s v := v = o s
  gap _ _ := False

theorem indemnity_realizable [DecidableEq K] [DecidableEq P] : JointlyRealizable (model K P) := by
  intro a ok
  refine ⟨_,rfl,?_⟩
  intro e s v law
  obtain ⟨contract,award,balance⟩ := autonomy a.history e.1 e.2 a.cut a.knownThrough ok.1 ok.2
  cases s with
  | contract => exact law.trans contract
  | award => exact law.trans award
  | balance => exact law.trans balance

end Obligations.Audit.IndemnityAutonomyConsistency
