import Audit.Trial272.Kernel
import Audit.BookCoercionMoney
import Audit.BookCoercionWork

namespace Obligations.Audit.Trial272.Repair
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookCoercion
def granted {P A : Type} {c : PerformanceInKind.Case P A} : PerformanceInKind.CourtRecord c → Bool
  | .noInKindOrder => false
  | _ => true
def readingOf (m : Nat) : Reading := if m == 0 then .author else .hypotheticalOrder

namespace P013
/- 1.6/1 · 32:6 · Obligations.Audit.BookCoercion.no_order
Заявитель К, подрядчик Д, ремонт по договору на 10. Слушание 8, исполнение 12. Ставка 3 за полный день после дня 9 только в гипотезе о присуждении · Предел принуждения к работе
0 — Сарбаш, препятствие в существе обязанности. 1 — отдельная гипотеза проекта о понуждении.
Первоначальная обязанность не оспорена. В альтернативе при допустимости понуждения присуждается ремонт, при просьбе также периодическая сумма. Открытый долг в таблице означает невыполненную работу, приказ означает наличие акта к срезу.
Поля фактов · cut:день оценки;asked:заявлена неустойка;mode:трактовка
Поля ведомости · debt:работа остаётся;order:присуждение;sum:астрент
Препятствие исключает приказ и начисление при ещё не исполненной обязанности. Дата исполнения меняет остаток работы. В альтернативе день 12 останавливает начисление.
Иной исход не приписан Сарбашу. При отсутствии просьбы из гипотетического акта используется только приказ, расчёт неустойки отключён. -/
def docketKey : String := "Заявитель К, подрядчик Д, ремонт по договору на 10. Слушание 8, исполнение 12. Ставка 3 за полный день после дня 9 только в гипотезе о присуждении · Предел принуждения к работе"

def inputs : List Input :=
  [hearing docketKey [1] 10 20 0,
   hearing docketKey [1] 12 20 0,
   hearing docketKey [1] 10 20 1,
   hearing docketKey [0] 10 20 1,
   hearing docketKey [1] 9 20 1,
   hearing docketKey [1] 12 20 1,
   hearing docketKey [1] 14 20 1,
   hearing docketKey [1] 14 20 0,
   hearing docketKey [0] 10 20 0]

def actual (ev : Input) : Outcomes :=
  let asked := ev.history.2.getD 0 0
  let cut := ev.cut.day
  let mode := ev.reading
  let j := job .hypotheticalOrder
  let block := readingOf mode == Reading.author
  let r := if block then restrictWork j else j
  let due := (BookElection.hearing r.file r.hearing).obligation.history
  let outstanding := match due with | .pending => true | .fulfilled e => decide (cut < e.day)
  let ordered := granted r.record
  one [bit outstanding,bit ordered,if on asked then r.record.accrued cut else 0]

def separate (ev : Input) : Outcomes :=
  let asked := ev.history.2.getD 0 0
  let cut := ev.cut.day
  let mode := ev.reading
  one [bit (cut < 12),mode,3 * mode * asked * (min cut 12-9)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let asked := ev.history.2.getD 0 0
  let cut := ev.cut.day
  let mode := ev.reading
  match sheet with
  | [debt,order,sum] =>
    sum ≤ order * asked * 9 && (mode != 0 || order + sum == 0) && debt == bit (cut<12)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0]],[[0,0,0]],[[1,1,3]],[[1,1,0]],[[1,1,0]],[[0,1,9]],[[0,1,9]],[[0,0,0]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem barred (j : BookFill.WorkCase String)
    (r : PerformanceInKind.CourtRecord (BookElection.hearing j.file (restrictWork j).hearing)) :
    ∀ day, r.accrued day = 0 := (no_order j r).2
end P013

namespace P014
/- 1.6/2 · 34:38 · Obligations.Audit.BookCoercion.amounts_exact
Заявитель К, подрядчик Д, ремонт по договору на 10. Слушание 8, исполнение 12. Ставка 3 за полный день после дня 9 только в гипотезе о присуждении · Раздельный расчёт астрента и необходимых расходов
0 — предел из книги. 1 — гипотетическое присуждение. Числа воспроизводят реконструкцию проекта с гл. 5 § 6 и гл. 2 § 2.
К дню 14 расходы понесены. Потолок необходимых затрат 15, экономия 4. В общий остаток включены 8 старшего и дополнительные расходы до вычета полученного. Требование к дополнительному должнику ограничено 4 и вложено в остаток.
Поля фактов · fee:счёт;paid:уплачено;mode:трактовка
Поля ведомости · court:астрент;expense:расходы;primary:главное;sub:дополнительное;total:общий остаток без астрента
Переход через потолок вниз уменьшает остаток и может уменьшить доступную дополнительную сумму. В иной трактовке меняется только астрент.
Уровень расходов, ограничение суммы вызова и иерархия заданы. Не выводится право на двойное получение. -/
def docketKey : String := "Заявитель К, подрядчик Д, ремонт по договору на 10. Слушание 8, исполнение 12. Ставка 3 за полный день после дня 9 только в гипотезе о присуждении · Раздельный расчёт астрента и необходимых расходов"

def inputs : List Input :=
  [hearing docketKey [18,6] 14 14 0,
   hearing docketKey [14,6] 14 14 0,
   hearing docketKey [15,6] 14 14 0,
   hearing docketKey [13,6] 14 14 0,
   hearing docketKey [18,6] 14 14 1,
   hearing docketKey [18,8] 14 14 1,
   hearing docketKey [18,8] 14 14 0,
   hearing docketKey [14,6] 14 14 1]

def actual (ev : Input) : Outcomes :=
  let fee := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let mode := ev.reading
  let j := job (readingOf mode)
  let q := {j.quote with fee := fee}
  let n := BookWork.lossBy j.file q j.spot j.method
  let rest := n - paid
  one [j.record.accrued ev.cut.day,n,rest,min rest j.called,j.flow.seniorDebt+rest]

def separate (ev : Input) : Outcomes :=
  let fee := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let mode := ev.reading
  let cash := min (fee-4) 11
  let allDebt := 8 + cash - paid
  one [9*mode,cash,allDebt-8,min 4 (allDebt-8),allDebt]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 1 0
  let mode := ev.reading
  match sheet with
  | [court,expense,primary,sub,total] =>
    court == 9*mode && primary + paid == expense && sub ≤ primary && total + paid == 8 + expense
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,11,5,4,13]],[[0,10,4,4,12]],[[0,11,5,4,13]],[[0,9,3,3,11]],[[9,11,5,4,13]],[[9,11,3,3,11]],[[0,11,3,3,11]],[[9,10,4,4,12]]] := by
  rw [trial.replay checked]
  rfl

theorem defaultAgreement (r : Reading) (y : BookFill.Block.values (BookFill.workBlock String))
    (h : BookFill.Block.solved ⟨none,.prohibited⟩ BookReadings.sarbash (BookFill.workBlock String)
      (BookFill.workSource (job r)) y) : checkedWork r y := amounts_exact r y h
end P014

end Obligations.Audit.Trial272.Repair
