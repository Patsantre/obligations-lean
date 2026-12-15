import Audit.SuretyConsistency
import Audit.BookExit
namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (a : Account P)

open SuretyConsistency

def filing (certain : Bool) : Assessment FilingBounds Unit :=
  ⟨⟨a.due,a.rest,if certain then a.rest else a.due,0⟩,t a 4,t a 6,()⟩

theorem filing_exact (certain : Bool) (n : Nat) :
    Witness filingModel (filing a certain) n ↔
      a.rest ≤ n ∧ n ≤ (if certain then a.rest else a.due) := by
  let x := filing a certain
  have sm := a.smaller
  have ranges : filingModel.possible x n ↔
      a.rest ≤ n ∧ n ≤ (if certain then a.rest else a.due) := by
    change (min a.due a.rest ≤ n ∧ n ≤ min a.due ((if certain then a.rest else a.due)+0)) ↔ _
    cases certain <;> simp [Nat.min_eq_right (Nat.le_of_lt sm)]
  refine ⟨fun w => ranges.mp w.1,fun bounds => ?_⟩
  have v := ranges.mpr bounds
  refine ⟨v,?_⟩
  intro _ _ f rule
  cases f with
  | exactAmount k => exact ((filing_unique _ _).mp rule).2 _ v
  | atLeast k => exact Nat.le_trans rule v.1
  | atMost k => exact Nat.le_trans v.2 rule
  | unresolved => trivial

theorem filing_gap_exact (certain : Bool) :
    filingModel.gap (filing a certain) () ↔ certain = false := by
  have sm := a.smaller
  change (∃ x y, (min a.due a.rest ≤ x ∧ x ≤ min a.due ((if certain then a.rest else a.due)+0)) ∧
    (min a.due a.rest ≤ y ∧ y ≤ min a.due ((if certain then a.rest else a.due)+0)) ∧ x ≠ y) ↔ _
  cases certain
  · exact ⟨fun _ => rfl,fun _ => ⟨a.rest,a.due,by simp [Nat.min_eq_right (Nat.le_of_lt sm),Nat.le_of_lt sm,Nat.ne_of_lt sm]⟩⟩
  · constructor
    · rintro ⟨x,y,h,k,d⟩
      simp only [if_true,Nat.add_zero] at h k
      omega
    · simp

end Obligations.Audit.BookExit
