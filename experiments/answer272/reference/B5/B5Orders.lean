import B5Facts
namespace B5
open Obligations Obligations.Audit Obligations.Audit.Trial272
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse

set_option maxRecDepth 32768
set_option maxHeartbeats 200000000

/-- Тот же платёж по тому же требованию и ветви проверки P144.
Изменена лишь известность позиции внутри дня. Исходная остановка передана пустым списком. -/
def orderBill (paid closing cut : Nat) (ord : Option Nat) : Outcomes :=
  let f := BookReviewCuts.file (some true) true .linked .dispatch (some closing) none
  let f := {f with withinDay := fun _ => ord, caseData := {f.caseData with
    receipts := if paid == 0 then [] else [BookPauseCuts.cash paid]}}
  match handle f BookPauseCuts.hold ⟨cut,0⟩ with
  | .ok (some r) =>
    let v := disposition r.review r.suspension
    match v with
    | .payAfterHold ⟨2,3,.perform ⟨.money 7,n⟩⟩ => one [Suspension.routeCode v,n,0]
    | .suspended ⟨2,3,.perform ⟨.money 7,n⟩⟩ ⟨41,0⟩ => one [Suspension.routeCode v,0,n]
    | _ => one [Suspension.routeCode v,0,0]
  | _ => []

def schedule (cut paid closing : Nat) (ord : Nat) : Record :=
  if closing < 5 then [3,0,0]
  else if cut < 41 then [2,0,17]
  else
    let credit := if 41 < cut || ord == 0 then paid else 0
    let rest := 17-credit
    [if rest == 0 then 0 else 5,rest,0]

def withOrders (paid cut last : Nat) :=
  [0,1].bind (fun k => orderBill paid last cut (some k))

def predicted (paid cut last : Nat) :=
  [0,1].map (schedule cut paid last)

theorem onlyTwoTimes (cut paid last k : Nat) :
    schedule cut paid last k = schedule cut paid last (if k = 0 then 0 else 1) := by
  by_cases h : k = 0 <;> simp [h,schedule]

theorem resolvedComparison (p : Nat) (h : p ∈ [9,17,18]) :
    orderBill p 5 41 none = [] ∧ withOrders p 41 5 = predicted p 41 5 ∧
    (withOrders p 41 5).map (fun r => r.get? 2) = [some 0, some 0] ∧
    (withOrders p 41 5).map (fun r => r.get? 1) = [some (17-p),some 17] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h <;> subst p <;> repeat' first | apply And.intro | rfl

theorem noDoubleUse (p t k : Nat) :
    let credited := if 41 < t || (41 = t && k == 0) then p else 0
    let r := schedule t p 5 k
    min 17 credited + r.getD 1 0 + r.getD 2 0 = 17 := by
  by_cases h : t < 41
  · simp [schedule,List.getD,h,show ¬ 41 < t by omega,show 41 ≠ t by omega]
  by_cases g : 41 < t
  · simp [schedule,List.getD,g,h]; omega
  have ht : t = 41 := by omega
  by_cases j : k = 0 <;> simp [schedule,List.getD,ht,j]
  omega

end B5
