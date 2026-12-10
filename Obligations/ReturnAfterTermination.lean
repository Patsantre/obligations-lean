import Obligations.Sale

/-! Сарбаш, § 1, п. 3, с. 18–19. Купля-продажа расторгнута, у покупателя
возникла обязанность вернуть полученную вещь. Модель начинается в этот момент.
До возврата покупатель остаётся собственником. Новый залог в примере действителен
и сохраняется при возврате. Снятие залога и согласие продавца в казус не входят. -/

namespace Obligations.ReturnAfterTermination

inductive Burden where
  | clear
  | pledged

inductive State where
  | awaiting (burden : Burden)
  | returned (burden : Burden)

inductive Step : State → State → Prop where
  | pledge : Step (.awaiting .clear) (.awaiting .pledged)
  | giveBack (b : Burden) : Step (.awaiting b) (.returned b)

/-- Для этой вещи предполагаем, что возврат передаёт собственность обратно продавцу. -/
def owner {Party Item : Type} (s : Sale Party Item) : State → Party
  | .awaiting _ => s.buyer
  | .returned _ => s.seller

inductive ReturnAct (Item : Type) where
  | giveBack (item : Item)

/-- Требование в период между расторжением и возвратом по условиям казуса.
Вопрос о требованиях продавца после получения обременённой вещи остаётся открытым. -/
def returnDutyBeforeHandover {Party Item : Type} (s : Sale Party Item) :
    Obligation Party (ReturnAct Item) where
  debtor := s.buyer
  creditor := s.seller
  content := .perform (.giveBack s.item)

/-- Пока вещь у покупателя, продавец имеет к нему требование возврата,
хотя собственником всё ещё является покупатель. Это верно и после залога. -/
theorem buyerOwnsAndOwesReturn {Party Item : Type} (s : Sale Party Item) (b : Burden) :
    owner s (.awaiting b) = s.buyer ∧
      (returnDutyBeforeHandover s).MatchesClaim s.seller s.buyer (.perform (.giveBack s.item)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Какое обременение продавец получит при непосредственном возврате? -/
theorem returnCarriesBurden (before after : Burden) :
    Step (.awaiting before) (.returned after) ↔ before = after := by
  constructor
  · intro step
    cases step
    rfl
  · intro same
    cases same
    exact Step.giveBack before

/-- Критерий автора для этого казуса сформулирован в предпосылке preserve.
Добросовестное действие покупателя в ожидании возврата должно сохранить
возможность немедленно вернуть вещь свободной от залога, если она была.
GoodFaith оценивает поведение покупателя, описанное переходом между двумя
состояниями обременения, пока вещь находится у него. -/
theorem pledgeFailsGoodFaith (GoodFaith : Burden → Burden → Prop)
    (preserve : ∀ a b, Step (.awaiting a) (.awaiting b) → GoodFaith a b →
      Step (.awaiting a) (.returned .clear) → Step (.awaiting b) (.returned .clear)) :
    ¬ GoodFaith .clear .pledged := by
  intro inGoodFaith
  have clearReturn := preserve .clear .pledged Step.pledge inGoodFaith (Step.giveBack .clear)
  have impossible := (returnCarriesBurden .pledged .clear).mp clearReturn
  cases impossible

end Obligations.ReturnAfterTermination
