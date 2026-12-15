import Audit.BookPortfolioPair
import Audit.BookPortfolioAll
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def samePayment (x z : Address Bool) :=
  x.2 = z.2 ∧ x.2 ≠ .surviving ∧ x.2 ≠ .untouched

def sameRemainder (x z : Address Bool) :=
  samePayment x z ∨ (x.2 = .surviving ∧ z.2 = .surviving)

private theorem pair_bounds (h : Bool → Lawsuits String String) (x : Address Bool) :
    lower pairPlan h x ≤ upper pairPlan h x := by
  have limits (d : Distribution) (day amount : Nat) (i : Bool) :=
    ((range endDate day amount _ _).mp
      (endpoints endDate day amount _ (summary_ok (receive cappedOut 5 d) endDate day (h i)).2).1).2
  obtain ⟨i,k⟩ := x
  cases i <;> cases k <;> first | exact Nat.le_refl _ | exact limits partialSale 8 500 false | exact limits majorSale 9 300 true

private theorem fixed_fields (h : Bool → Lawsuits String String) (x z : Address Bool)
    (link : samePayment x z) : lower pairPlan h x = lower pairPlan h z := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := z
  change k = l ∧ k ≠ .surviving ∧ k ≠ .untouched at link
  obtain ⟨rfl,a,b⟩ := link
  cases k <;> first | contradiction | (cases i <;> cases j <;> rfl)

theorem shared_payment_all :
    JointlyRealizable (Portfolio.combined pairPlan samePayment (fun _ => True)) := by
  apply by_selection _ _ _ (lower pairPlan)
  · exact fun h _ x => ⟨Nat.le_refl _,pair_bounds h x⟩
  exact fun h _ => fixed_fields h

theorem distinct_remainders :
    (pairPlan false).low [later] .surviving = 500 ∧
    (pairPlan true).high [later] .surviving = 300 ∧
    ¬ JointlyRealizable (Portfolio.combined pairPlan sameRemainder (fun _ => True)) := by
  refine ⟨rfl,rfl,?_⟩
  intro joint
  have bad : 500 ≤ 300 := (Portfolio.joint_iff pairPlan sameRemainder (fun _ => True)).mp joint (fun _ => [later]) trivial
    (false,.surviving) (true,.surviving) (.direct (.inr ⟨rfl,rfl⟩))
  omega

end Obligations.Audit.BookFill.ChargeTests
