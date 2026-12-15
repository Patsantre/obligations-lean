import Audit.BookPortfolioTests
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def sharedAmount (h : Bool → Lawsuits String String) (n : Nat) :=
  ∀ i, (pairPlan i).low (h i) .surviving ≤ n ∧ n ≤ (pairPlan i).high (h i) .surviving

theorem remainder_scope (scope : (Bool → Lawsuits String String) → Prop) :
    JointlyRealizable (Portfolio.combined pairPlan sameRemainder scope) ↔
      ∀ h, scope h → ∃ n, sharedAmount h n := by
  rw [Portfolio.joint_iff]
  constructor
  · intro test h ok
    obtain ⟨pick,bounds,same⟩ := (intervals_exact ..).mpr (test h ok)
    refine ⟨pick (false,.surviving),?_⟩
    intro i
    rw [same (false,.surviving) (i,.surviving) (.inr ⟨rfl,rfl⟩)]
    exact bounds (i,.surviving)
  intro test h ok
  obtain ⟨n,shared⟩ := test h ok
  have base := (Portfolio.joint_iff ..).mp shared_payment_all h trivial
  obtain ⟨pick,bounds,same⟩ := (intervals_exact ..).mpr base
  let assign : Address Bool → Nat := fun x => match x.2 with
    | .surviving => n
    | _ => pick x
  apply (intervals_exact ..).mp
  refine ⟨assign,?_,?_⟩
  · rintro ⟨i,k⟩
    cases k <;> first | exact bounds (i,_) | exact shared i
  rintro ⟨i,k⟩ ⟨j,l⟩ link
  change (k = l ∧ k ≠ .surviving ∧ k ≠ .untouched) ∨ (k = .surviving ∧ l = .surviving) at link
  rcases link with ⟨rfl,a,b⟩ | ⟨rfl,rfl⟩
  · have eq := same (i,k) (j,k) ⟨rfl,a,b⟩
    cases k <;> first | contradiction | exact eq
  rfl

def pendingPair : Bool → Lawsuits String String
  | false => [{suit with principalClaimed := 550}]
  | true => [later]

theorem overlap_control :
    (pairPlan false).low (pendingPair false) .surviving = 250 ∧
    (pairPlan false).high (pendingPair false) .surviving = 500 ∧
    (∀ n, sharedAmount pendingPair n ↔ n = 300) ∧
    JointlyRealizable (Portfolio.combined pairPlan sameRemainder (fun h => h = pendingPair)) := by
  have solution : sharedAmount pendingPair 300 := by
    intro i
    cases i
    · change 250 ≤ 300 ∧ 300 ≤ 500
      decide
    change 300 ≤ 300 ∧ 300 ≤ 300
    decide
  refine ⟨rfl,rfl,?_,(remainder_scope _).mpr (by rintro _ rfl; exact ⟨300,solution⟩)⟩
  intro n
  exact ⟨fun h => Nat.le_antisymm (h true).2 (h true).1,fun e => e.symm ▸ solution⟩

end Obligations.Audit.BookFill.ChargeTests
