import Audit.MaintenanceConsistency
import Audit.PersonalLiquidationConsistency
import Audit.BookExit
namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (a : Account P)

open PersonalLiquidationConsistency MaintenanceConsistency

def support : Assessment (MaintenanceConsistency.History P Unit Unit) Unit :=
  let level : MaintenanceIndexation.Minimum := {regional := .set ⟨a.rest,a.positive⟩}
  let higher : MaintenanceIndexation.Minimum := {regional := .set ⟨a.due-a.rest,Nat.sub_pos_of_lt a.smaller⟩}
  ⟨⟨⟨a.key.debtor,a.key.creditor,.otherDirectSupport,a.rest,
    {dueDay := a.first,method := .subsistence level level 0},
    {dueDay := a.first+1,method := .subsistence level higher a.rest},Nat.lt_succ_self _⟩,[]⟩,
    t a 1,t a 6,()⟩

def ending (s : Sequence) : Assessment Sequence Unit := ⟨s,⟨5,0⟩,⟨6,0⟩,()⟩

def supportLaw (s : Sequence) :=
  ∃ x y, Witness maintenance (support a) x ∧ Witness model (ending s) y ∧
    x.payer = a.key.debtor ∧ x.recipient = a.key.creditor ∧
    x.balances .first = .ok a.rest ∧ x.balances .second = .ok (y .beforeBoth).1 ∧
    (y .beforeBoth).1 = a.due-a.rest ∧ y .firstDate = (0,7) ∧ y .afterBoth = (0,7)

theorem support_exact (s : Sequence) : supportLaw a s ↔
    due (support a).history (t a 1).day .first = .ok a.rest ∧
    due (support a).history (t a 1).day .second = .ok 3 ∧ a.due-a.rest = 3 := by
  constructor
  · rintro ⟨x,y,h,w,_,_,one,two,three,_⟩
    have eq : (y .beforeBoth).1 = 3 := by rw [w.1]; cases s <;> rfl
    rw [eq] at two three
    exact ⟨(h.1.2.2 _).symm.trans one,(h.1.2.2 _).symm.trans two,three.symm⟩
  · rintro ⟨one,two,three⟩
    have ok : maintenance.admissible (support a) := by
      change (t a 6).before (t a 1) = false
      simp [Moment.before,t]; omega
    obtain ⟨x,h⟩ := maintenance_realizable _ ok
    obtain ⟨y,w⟩ := joint_termination (ending s) ⟨rfl,rfl⟩
    refine ⟨x,y,h,w,h.1.1,h.1.2.1,(h.1.2.2 _).trans one,?_,?_,?_,?_⟩
    · rw [h.1.2.2,w.1]
      cases s <;> exact two
    all_goals rw [w.1]; try rw [three]
    all_goals cases s <;> rfl

end Obligations.Audit.BookExit
