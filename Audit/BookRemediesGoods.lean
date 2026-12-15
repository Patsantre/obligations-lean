import Audit.BookRemediesOrder
import Audit.BookPartiesUnknown
namespace Obligations.Audit.BookRemedies
open ChoiceOfPerformance Consistency Composition

/- С. 30. Три способа защиты покупателя в примере с ненадлежащим качеством.
Условия их доступности уже установлены на дату рассмотрения. -/
inductive Goods where
  | deliver | reducePrice | repairFree | reimburseRepair
  deriving DecidableEq

def remedies : Alternative Goods where
  available g := g ≠ .deliver
  multiple := ⟨.reducePrice,.repairFree,by decide,by decide,by decide⟩
  holder := holder (some (.statute,.creditor))

instance : DecidablePred remedies.available := fun g => inferInstanceAs (Decidable (g ≠ Goods.deliver))

inductive SaleStage where
  | initial | defective
  deriving DecidableEq

def required (stage : SaleStage) (ns : List (Notice Goods)) : Option Goods :=
  match stage with
  | .initial => some .deliver
  | .defective => first remedies ns

theorem buyer_exact (actor : Holder) (g : Goods) (delivered : Bool) :
    required .defective [⟨actor,g,delivered⟩] = some g ↔
      delivered = true ∧ actor = .creditor ∧
        (g = .reducePrice ∨ g = .repairFree ∨ g = .reimburseRepair) := by
  cases actor <;> cases g <;> cases delivered <;> decide

theorem change_of_stage (ns : List (Notice Goods)) :
    required .initial ns = some .deliver ∧ required .defective ns ≠ some .deliver := by
  refine ⟨rfl,fun h => ?_⟩
  exact (registry remedies ns _ h).1 rfl

theorem binding_sale {P : Type} (seller buyer : P) (ne : seller ≠ buyer)
    (ns : List (Notice Goods)) (g : Goods) (h : required .defective ns = some g) :
    let r := BookParties.version seller (.perform g) buyer ne
    (∀ rest, required .defective (ns ++ rest) = some g) ∧
      ∀ p d x, BookParties.right r ⟨p,d,.perform x⟩ ↔ p = buyer ∧ d = seller ∧ x = g := by
  intro r
  refine ⟨fun rest => binding remedies ns rest _ h,?_⟩
  intro p d x
  simp [r,BookParties.version_exact]

theorem third_may_choose {P : Type} (seller buyer third : P)
    (ne : seller ≠ buyer) (out : third ≠ seller) (grant : Authority)
    (a : Alternative Goods) (granted : a.holder = holder (some (grant,.thirdParty)))
    (item : Goods) (ok : a.available item) :
    Fixes a .awaitingChoice (.choiceBy .thirdParty) (.fixed item) ∧
      ∀ c x, ¬ BookParties.right (BookParties.version seller (.perform item) buyer ne)
        ⟨c,third,x⟩ := by
  refine ⟨(timelyChoice_iff ..).mpr ⟨granted.symm,ok⟩,?_⟩
  intro c x h
  exact out ((BookParties.version_exact _ _ _ _ _).mp h).2.1

end Obligations.Audit.BookRemedies
