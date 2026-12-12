import Obligations.ChoiceTiming

namespace Obligations.ChoiceTiming
open ChoiceOfPerformance PerformanceTerm

/-- Судьбу уже доставленных заявлений книга прямо не устанавливает.
Оба результата хранят дату выбора вместе с выбранным предметом. -/
inductive ReviewedChoice (P : Type) where
  | agreed (choice : Option (Nat × P))
  | interpretationRequired (atDeclaration onReview : Option (Nat × P))
  deriving DecidableEq

def ReviewedChoice.compare [DecidableEq P] (atDeclaration onReview : Option (Nat × P)) :
    ReviewedChoice P :=
  if atDeclaration = onReview then .agreed atDeclaration
  else .interpretationRequired atDeclaration onReview

theorem reviewedChoice_agreed_iff [DecidableEq P] (x y answer : Option (Nat × P)) :
    ReviewedChoice.compare x y = .agreed answer ↔ x = answer ∧ y = answer := by
  by_cases h : x = y <;> simp_all [ReviewedChoice.compare] <;> exact fun a b => h (a.trans b.symm)

/-- Срок выбора зависит от события. makeDeadline задаёт назначение срока
(prescribed, onlyDuring или byPerformanceTerm). Первая реконструкция
оценивает полномочия по сведениям на день заявления. Вторая использует
установленную к дате разбора юридическую дату события. В обоих расчётах
само событие и доставка проверяются на соответствующую историческую дату. -/
def reviewChoiceAfterEvent [DecidableEq P] (a : Alternative P) [DecidablePred a.available]
    (makeDeadline : Term → Deadline a.holder) (trigger : Trigger) (allowance : Allowance)
    (cal : Calendar) (formed asOf : Nat) (events : List (Event P)) : ReviewedChoice P :=
  let evaluate := fun (facts : Trigger) =>
    (electionAsOf a (makeDeadline (.afterEvent facts allowance)) cal formed asOf events).map
      (fun e => (e.day, e.selected))
  let atDeclaration := evaluate trigger
  match trigger.ruling with
  | some r => if r.availableOn ≤ asOf then
      ReviewedChoice.compare atDeclaration (evaluate ⟨r.recognizedOccurrence, none⟩)
    else .agreed atDeclaration
  | none => .agreed atDeclaration

end Obligations.ChoiceTiming
