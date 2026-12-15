import Audit.BookMixedRiskCase
namespace Obligations.Audit.BookMixedRisk
open Damages CreditorConduct Responsibility
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def shared := Reason.sharedBreach yes yes yes
def omitted := Reason.couldMitigate yes yes yes

theorem amount (why : Reason) (base left paid : Nat)
    (positive : base ≠ 0) (bound : left ≤ base)
    (power : (review why base left).power (t 7) = .mayReduce ∨
      ((review why base left).power (t 7) = .mustReduce ∧ left ≠ base)) :
    let f := file why base left paid
    f.assessLoss f.receipts (t 7) (t 7) = .ok ⟨base,0,0,base-left⟩ := by
  intro f
  have item : f.itemize f.receipts (t 7) (t 7) =
      .ok (⟨0+base,0,0+min base 0,0⟩,0) := by rfl
  have sel : CreditorConduct.select f.creditorConduct f.ref .allDamages (t 7) =
      .ok (some (review why base left)) := by
    simp [CreditorConduct.select,f,file,review,t,Moment.before,List.filter,List.foldl,
      bind,Except.bind,pure,Except.pure]
  have ded := orderedDeduction (review why base left) (t 7) (t 7) ⟨base,left,t 5⟩
    base 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl positive bound power
  simp [File.assessLoss,item,sel,Loss.net,bind,Except.bind,pure,Except.pure]
  erw [ded]
  
theorem net (why : Reason) (base left paid : Nat)
    (positive : base ≠ 0) (bound : left ≤ base)
    (power : (review why base left).power (t 7) = .mayReduce ∨
      ((review why base left).power (t 7) = .mustReduce ∧ left ≠ base)) :
    let view := fun (x : Award Nat (Nat × Nat)) => (x.furtherReduction404,x.damages)
    (award false false why base left paid).map view = .ok (base-left,left-paid) ∧
    (award true true why base left paid).map view = .ok (base-left,left-paid) := by
  intro view
  rw [← (sameReduction why base left paid).2.2.1,and_self]
  let f := file why base left paid
  have loss := amount why base left paid positive bound power
  change f.assessLoss f.receipts (t 7) (t 7) = _ at loss
  have entries : f.entries (t 7) (t 7) = .ok f.receipts := by
    simp [File.entries,f,file,t,event,Moment.before,List.filter,List.forIn,List.forIn.loop,
      bind,Except.bind,pure,Except.pure]
  have yes : f.actionable (some ⟨event,.liable⟩) (t 7) (t 7) false = .ok true := by rfl
  change (f.award (some ⟨event,.liable⟩) (t 7) (t 7) Prod.mk).map view = _
  have noneP : f.penalty = none := rfl
  simp [File.award,noneP,yes,entries,loss,bind,Except.bind,pure,Except.pure,Option.any,Option.elim]
  change Except.ok (base-left,(base-(base-left))-(0+paid)) =
    (Except.ok (base-left,left-paid) : Except (Issue Nat) _)
  rw [show base - (base-left) = left by omega,Nat.zero_add]

end Obligations.Audit.BookMixedRisk
