import Obligations.PerformanceInKind
import Obligations.Impossibility

/-! Постоянная ставка за полный период, присуждена передача одной вещи.
Общее обоснование у Сарбаша (с. 33–35, 327–329), отдельная трактовка момента
остановки начисления — п. 35 постановления Пленума ВС № 7 от 24.03.2016.
Используется та же суточная шкала, что и для фактического исполнения
в CourtRecord.accrued. Дробные периоды и изменение ставки вне этого расчёта. -/
namespace Obligations.PerformanceInKind
open Impossibility Discharge
open Surety (Moment)

structure OrderedItem where
  contract : String
  duty : String
  episode : String
  opens : Moment
  completeThrough : Moment

/-- Журнал выводится из обязанности, передача которой присуждена судом. -/
def OrderedItem.lossAt [DecidableEq Party] (item : OrderedItem) (c : Case Party Act)
    (loss : Loss Party) (cut asOf : Moment) : Except (Damages.Issue String) (Result Party) := do
  let schedule := Delay.Schedule.ofDatedDuty item.contract item.duty item.episode c.obligation item.opens item.completeThrough
  let duty : Duty String Party := ⟨{schedule}, false⟩
  if loss.target != duty.target || loss.extent != .whole then throw .scope
  if loss.when.day ≤ c.asOf || item.completeThrough.before cut then throw .chronology
  loss.apply {duties := [duty]} cut asOf

private def chargeThrough (day lost : Nat) : Status → Except (Damages.Issue String) Nat
  | .riskRemains | .extinguished => .ok (min day lost)
  | .unaffected | .stillPossible => .ok day
  | .temporarilyBlocked => .error .scope

/-- Дата доказанности передаётся отдельно от даты среза. Вопрос о временном
препятствии и отсрочке исполнения требует отдельного судебного основания. -/
def CourtRecord.accruedWithLoss [DecidableEq Party] {c : Case Party Act} (record : CourtRecord c)
    (item : OrderedItem) (loss : Loss Party) (cut asOf : Moment) : Except (Damages.Issue String) Nat := do
  let r ← item.lossAt c loss cut asOf
  return record.accrued (← chargeThrough cut.day loss.when.day r.status)

theorem CourtRecord.accruedWithLoss_stops [DecidableEq Party] {c : Case Party Act}
    (record : CourtRecord c) (item : OrderedItem) (loss : Loss Party) (cut asOf : Moment) (r : Result Party)
    (verified : item.lossAt c loss cut asOf = .ok r)
    (permanent : r.status = .riskRemains ∨ r.status = .extinguished) (later : loss.when.day ≤ cut.day) :
    record.accruedWithLoss item loss cut asOf = .ok (record.accrued loss.when.day) := by
  rcases permanent with h | h <;>
    simp [accruedWithLoss, verified, h, chargeThrough, Nat.min_eq_right later, Bind.bind, Except.bind, pure, Except.pure]

end Obligations.PerformanceInKind
