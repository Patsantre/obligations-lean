import Audit.BookDatedBoundary
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def rebuild (d : Distribution) : Option (DebtPath String) := do
  let row ← (reviewed limited d provedIV 5 endDate enteredIV examined).toOption.join
  let base := {initialPath with amount := row.assigned, running := {account := PluralObligation.Account.start _}}
  let state ← ((pathFile base).atTime transferPlan.cut transferPlan.known).toOption
  return {base with running := state.1, decision := state.2}

def nextSale := allocation decrease 401
def corrected := (rebuild nextSale).get (by rfl)

theorem routeOK : PathOK corrected := by
  refine ⟨by decide,rfl,rfl,by decide,by decide,by decide,?_,by rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    by decide,by decide,rfl,rfl,rfl⟩
  intro t h
  cases h
  rfl

def accountNext : BookFill.Collection String String nextSale :=
  ((titleFile limited nextSale provedIV endDate caseIV).atTime caseIV.received).toOption.get (by rfl)

theorem basicNext : TitleOK limited nextSale provedIV endDate caseIV accountNext := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,(by intro t h; cases h),by decide,by decide,rfl,rfl,rfl,by decide,?_,by rfl,?_⟩
  · refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
    intro e mem
    cases mem
  apply AssignmentRiskConsistency.admissible_of_result _ _ _ _ (by rfl)

theorem registeredNext : TitleOK limited nextSale provedIV endDate enteredIV accountNext := by
  refine {basicNext with registration := ?_}
  refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
  intro e mem _
  change e ∈ [registerIV] at mem
  simp at mem
  subst e
  rfl


theorem nextLink : pathLink corrected limited nextSale provedIV 5 endDate enteredIV examined :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,
    ((reviewed limited nextSale provedIV 5 endDate enteredIV examined).toOption.join.get (by rfl)),
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rebuilt : corrected.amount = 349 ∧ corrected.running.account.remaining = 99 ∧
    (estateInput corrected).ledger.debt.claim.quantity = 99 ∧
    amountsAfter corrected = some (79,some 50) := ⟨rfl,rfl,rfl,rfl⟩

variable (part objected intact yes : Bool) (seq : Sequence)
theorem restored105 :
    ¬ realized part objected intact yes seq decrease 401 ∧
    linkedAt corrected part objected intact yes seq decrease 401 ⟨some 2,some 3,3,3⟩ accountNext :=
  ⟨(adjacent ..).2,certifyAt _ _ _ _ _ _ _ _ _ _ routeOK ⟨rfl,rfl,rfl⟩ (by decide)
    registeredNext rfl nextLink⟩

end Obligations.Audit.BookEarlySale
