import Audit.BookLossCutsMarket
import Audit.BookLossCutsValue
import Audit.BookLossCutsRules
namespace Obligations.Audit.BookLossCuts
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)
open Penalty (DamagesRule)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (s other : Nat) (r : DamagesRule) (x y a b : Nat)

theorem selected :
    outstanding r = .ok (2000,600) ↔ r = .offset := by
  rw [splitAward,Except.ok.injEq]
  cases r <;> decide

theorem inversePrices :
    differenceAt s = .ok 1400 ∧ BookSpread.check (paired 700 other) = true ↔
      s = 1400 ∧ other = 600 := by
  rw [sample,compatible]
  omega

def shared (i j k h : Bool) (t : Sequence) (price reverse : Nat)
    (rule : DamagesRule) (u v left right : Nat) :=
  BookPackageCuts.shared i j k h t false false false false true 3 2 2 1 1 0 2 1 1 ∧
  BookPackage.flags [] none 10 10 = .ok (true,true,false,false) ∧
  market.basis (day 26) = .ok ("Тула",24) ∧
  profit.value market (day 26) (day 30) = .ok ⟨0,300⟩ ∧
  (differenceAt price = .ok 1400 ∧ BookSpread.check (paired 700 reverse) = true) ∧
  outstanding rule = .ok (2000,600) ∧
  report rule price 24 = .ok (0,2300,300,2000,600) ∧
  BookRemedy.result (model rule) u v = (left,right)

def accept (price reverse : Nat) (rule : DamagesRule) (u v left right : Nat) :=
  decide (price = 1400 ∧ reverse = 600 ∧ rule = .offset ∧
    2000-u-(v-600) = left ∧ 600-v-(u-2000) = right)

theorem offsets :
    BookRemedy.result (model .offset) x y = (a,b) ↔
    2000-x-(y-600) = a ∧ 600-y-(x-2000) = b := by
  rw [BookRemedy.formula]
  simp [model,BookRemedy.balances,BookRemedy.base]

theorem decision105 :
    accept s other r x y a b = true ↔ shared part objected intact yes seq s other r x y a b := by
  have base := (BookPackageCuts.examples105 part objected intact yes seq false false false).1
  have prof : profit.value market (day 26) (day 30) = .ok ⟨0,300⟩ := saved 500 200
  rw [shared,and_iff_right base,and_iff_right BookPackage.waiting.2,
    and_iff_right ((pricing 26).mpr (by decide)),and_iff_right prof,inversePrices,selected,
    accept,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,rfl,rfl,u,v⟩
    exact ⟨⟨rfl,rfl⟩,rfl,workAt.2.2.1,(offsets ..).mpr ⟨u,v⟩⟩
  · rintro ⟨⟨rfl,rfl⟩,rfl,_,t⟩
    exact ⟨rfl,rfl,rfl,(offsets ..).mp t⟩

end Obligations.Audit.BookLossCuts
