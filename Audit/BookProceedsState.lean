import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def reconciled (route : DebtPath String) (n : Nat) :=
  PathOK route ∧ route.id = continued.id ∧ route.debtor = continued.debtor ∧
  route.holder = continued.holder ∧ route.opening = endDate ∧
  route.change = transferPlan ∧ route.estate = inheritedPlan ∧
  route.amount = n ∧ route.running.account.remaining = n-250 ∧
  (estateInput route).ledger.debt.claim.quantity = n-250 ∧
  amountsAfter route = some (n-270,some (min 50 (n-270)))

theorem readRoute (n : Nat) (pos : 0 < n) (h : testRoute n = true) :
    ∃ route, routeOf n = some route ∧ reconciled route n := by
  cases he : transitionOf n with
  | none => simp [testRoute,he] at h
  | some pair =>
    rcases pair with ⟨b,d⟩
    simp only [testRoute,he,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨mode,time,bal⟩,after⟩ := h
    let route := {base n with running := b, decision := d}
    have post : (pathFile (base n)).atTime transferPlan.cut transferPlan.known = .ok (b,d) := by
      unfold transitionOf at he
      cases hx : (pathFile (base n)).atTime transferPlan.cut transferPlan.known <;>
        simp [hx,Except.toOption] at he
      exact congrArg Except.ok he
    refine ⟨route,by simp [routeOf,he,route],?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,bal,bal,after⟩
    exact ⟨pos,rfl,rfl,path_ok.distinct,path_ok.incoming,path_ok.different,path_ok.consent,
      post,mode,time,rfl,rfl,rfl,rfl,rfl,path_ok.creditor,path_ok.predecessor,rfl,rfl,rfl⟩

end Obligations.Audit.BookEarlySale
