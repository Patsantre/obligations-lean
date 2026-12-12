import Obligations.ChoiceTiming

/-! Сопоставление определения срока и права выбора в ревизии 323d2da.
Период для выбора равен сроку исполнения. Оба заявления доставлены после
его последнего дня. На дату оценки юридическая дата события установлена. -/
namespace Obligations.Audit.Systematic
open ChoiceOfPerformance ChoiceTiming PerformanceTerm

private def alternatives : Alternative Bool :=
  { available := fun _ => True, multiple := ⟨false, true, by decide, trivial, trivial⟩ }
private instance : DecidablePred alternatives.available := fun _ => isTrue trivial
private def period (start : Trigger) := Term.afterEvent start (.calendarDays 3 (by decide))

private def observed : Trigger := ⟨some 10, none⟩
private def establishedByCourt : Trigger := ⟨none, some ⟨20, some 10⟩⟩
private def notices : List (Event Bool) :=
  [⟨.notice .creditor (.received 14), true⟩, ⟨.notice .debtor (.received 15), false⟩]

private def selection (start : Trigger) (asOf : Nat) :=
  (electionAsOf alternatives (.byPerformanceTerm (period start)) {} 1 asOf notices).map (·.selected)

theorem courtDeadlineAndChoiceDisagree :
    (period establishedByCourt).schedule {} 19 = .awaitingEvent ∧
    (period establishedByCourt).schedule {} 20 = .determined ⟨11, 13, by decide⟩ ∧
    (period observed).schedule {} 20 = (period establishedByCourt).schedule {} 20 ∧
    selection observed 20 = some true ∧ selection establishedByCourt 20 = some false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Obligations.Audit.Systematic
