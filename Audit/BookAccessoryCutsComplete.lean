import Audit.BookAccessoryCutsShared
namespace Obligations.Audit.BookAccessoryCuts
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def portfolio : Sources Nat 2 2 :=
  ⟨fun i => if i = 0 then 12 else 8, fun i j =>
    ⟨1,if i = 0 then .pledge else .surety,decide (i = 0 ∨ j = 0),
      some (if i = 0 then (if j = 0 then 10 else 9) else 3),false,true⟩⟩

def paid : Payments 2 2 := fun i j => if j = 0 then (if i = 0 then 6 else 1) else 0
def atDay (d : Nat) := position sale 1 reversed 20 d
def pool (d : Nat) (b : Bool) := policy reversed 20 d portfolio b
def loan : Installments Nat Nat := ⟨1,1,0,1,20,[⟨2,20⟩],rfl,[]⟩
def deadline (d : Nat) : Term := .fixed ⟨d,d,Nat.le_refl _⟩

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio

theorem examples105 :
    Sheet ∧ limit (atDay 12) (pool 12 false) 20 = 0 ∧
    limit (atDay 13) (pool 13 false) 20 = 15 ∧ limit (atDay 13) (pool 13 true) 20 = 0 ∧
    total paid = 7 ∧ safe (atDay 13) (pool 13 false) 20 paid := by
  refine ⟨(decision105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio).mp (by decide),rfl,rfl,rfl,rfl,?_⟩
  refine ⟨fun i => ⟨⟨fun j => ?_,?_⟩,?_⟩,by decide⟩
  all_goals revert i
  all_goals try revert j
  all_goals decide

theorem boundary105 :
    Sheet ∧
    (∃ x, safe (atDay 13) (pool 13 false) 20 x ∧ total x = 15) ∧
    (∀ k, (∃ y, safe (atDay 13) (pool 13 false) 20 (add paid y) ∧ total y = k) ↔ k ≤ 8) ∧
    limit (atDay 13) (pool 13 true) 20 ≠ limit (atDay 13) (pool 13 false) 20 ∧
    limit (loanPosition loan (.invalid (deadline 13)) {} 13) portfolio 20 = 15 ∧
    limit (loanPosition loan (.invalid (deadline 14)) {} 13) portfolio 20 = 0 := by
  obtain ⟨h,_,v,_,t,u⟩ := examples105 part objected intact yes seq
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · exact ((recovery105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio 13 (by decide) (by decide) (by decide) false 15).mp (by decide)).2
  · intro k
    have e := extension105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio h 13 (by decide) (by decide) (by decide) false paid u k
    change (∃ y, safe (atDay 13) (pool 13 false) 20 (add paid y) ∧ total y = k) ↔
      total paid + k ≤ limit (atDay 13) (pool 13 false) 20 at e
    rw [e,t,v]
    omega
  · exact (difference105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio h 13 (by decide) (by decide) (by decide)).mpr
      ⟨⟨rfl,13,by decide,by decide,by decide⟩,by decide⟩
  · have e := loan105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio h 13 (by decide) (by decide) (by decide) loan {} (deadline 13) rfl rfl
    exact (e.2.1 rfl 20).symm.trans v
  have e := loan105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio h 13 (by decide) (by decide) (by decide) loan {} (deadline 14) rfl rfl
  exact e.2.2 rfl 20

end Obligations.Audit.BookAccessoryCuts
