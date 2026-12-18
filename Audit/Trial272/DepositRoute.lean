import Audit.Trial272.Kernel
import Audit.BookLodgeTraceConsequences
import Audit.BookLodgeTraceResult

namespace Obligations.Audit.Trial272.DepositRoute
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Deposit BookLodgeTrace
def venueOf : Nat → Venue
  | 0 => .notary
  | 1 => .court true
  | _ => .court false
def what : Nat → Asset
  | 1 => .money
  | 2 => .security
  | _ => .otherMovable
def depositFor (ed : Edition) (a : Asset) (v : Venue) (b : Basis) :=
  let p := lodge ed a v b 5 100
  let n := p.elim 0 (fun x => x.credited 10)
  one [bit p.isSome,n,100-n]
def paidIf (allowed : Bool) := if allowed then one [1,100,0] else one [0,0,100]

namespace P070
/- 2.24/1 · 104:24 · Obligations.Audit.BookLodgeTrace.route_iff
Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Законное основание и компетенция при обычном депозите
Сарбаш, редакция книги. Вопрос законного основания.
Предмет 1 деньги, 2 ценные бумаги, 3 иная движимая вещь. Орган 0 нотариус, 1 полномочный суд, 2 иной суд. Установлено отсутствие получателя на месте. При допуске принято всё, дальнейших событий нет.
Поля фактов · assetId:предмет;venueId:орган;blocked:мешает исполнению
Поля ведомости · possible:обычный депозит;credited:учтено;unpaid:не покрыто внесением
Суд без полномочия, иной предмет или отсутствие причинного препятствия дают разные причины отказа в учёте вклада.
Компетенция и надлежащий предмет оцениваются по входным фактам. -/
def docketKey : String := "Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Законное основание и компетенция при обычном депозите"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 10 10 0,
   hearing docketKey [1,2,1] 10 10 0,
   hearing docketKey [1,0,1] 10 10 0,
   hearing docketKey [2,1,1] 10 10 0,
   hearing docketKey [3,1,1] 10 10 0,
   hearing docketKey [1,1,0] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let assetId := ev.history.2.getD 0 0
  let venueId := ev.history.2.getD 1 0
  let blocked := ev.history.2.getD 2 0
  let o : Obstacles := ⟨on blocked,true,false,false,false,false⟩
  depositFor .book2016 (what assetId) (venueOf venueId) (.legal o)

def separate (ev : Input) : Outcomes :=
  let assetId := ev.history.2.getD 0 0
  let venueId := ev.history.2.getD 1 0
  let blocked := ev.history.2.getD 2 0
  paidIf (assetId ≤ 2 && venueId ≤ 1 && on blocked)

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [possible,credited,unpaid] =>
    credited+unpaid==100 && credited == possible*100
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,0]],[[0,0,100]],[[1,100,0]],[[1,100,0]],[[0,0,100]],[[0,0,100]]] := by
  rw [trial.replay checked]
  rfl
end P070

namespace P071
/- 2.24/1/1 · 106:7 · Obligations.Audit.BookLodgeTrace.cause
Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · По адресу исполнения отсутствуют получатели
Сарбаш, один законный случай невозможности исполнения.
Оба признака проверяются в месте из гл. 2 § 10. Других препятствий нет, все требования к денежному внесению нотариусу соблюдены.
Поля фактов · blocked:препятствие исполнению;creditor:20 присутствует;agent:уполномоченный присутствует
Поля ведомости · possible:обычный депозит;credited:учтено;unpaid:не покрыто внесением
Представитель на месте исключает это основание даже при отсутствии 20. При иной возможности исполнить одного отсутствия недостаточно.
Наличие других лиц с полномочиями контролируется отдельно. В пограничной строке с присутствием рассматривается заявленное препятствие, связь с отсутствием не подтверждается. -/
def docketKey : String := "Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · По адресу исполнения отсутствуют получатели"

def inputs : List Input :=
  [hearing docketKey [1,0,0] 10 10 0,
   hearing docketKey [1,0,1] 10 10 0,
   hearing docketKey [1,1,0] 10 10 0,
   hearing docketKey [0,0,0] 10 10 0,
   hearing docketKey [0,0,1] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let creditor := ev.history.2.getD 1 0
  let agent := ev.history.2.getD 2 0
  let o : Obstacles := ⟨on blocked,!on creditor && !on agent,false,false,false,false⟩
  depositFor .book2016 .money .notary (.legal o)

def separate (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let creditor := ev.history.2.getD 1 0
  let agent := ev.history.2.getD 2 0
  paidIf (on blocked && (creditor+agent==0))

def balance (ev : Input) (sheet : Record) : Bool :=
  let blocked := ev.history.2.getD 0 0
  match sheet with
  | [possible,credited,unpaid] =>
    credited+unpaid==100 && credited == possible*100 && possible ≤ blocked
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,0]],[[0,0,100]],[[0,0,100]],[[0,0,100]],[[0,0,100]]] := by
  rw [trial.replay checked]
  rfl
end P071

namespace P072
/- 2.24/1/2 · 106:20 · Obligations.Audit.BookLodgeTrace.cause
Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Недееспособность кредитора при отсутствии представителя
Сарбаш, один законный случай невозможности исполнения.
Проверяется юридический статус 20 и наличие представителя. Других препятствий нет, все требования к денежному внесению нотариусу соблюдены.
Поля фактов · blocked:препятствие исполнению;incapable:недееспособен;proxy:есть представитель
Поля ведомости · possible:обычный депозит;credited:учтено;unpaid:не покрыто внесением
При представителе статус кредитора сам по себе не позволяет учесть депозит. Причинное препятствие также необходимо.
Дееспособность и полномочия заданы. Наличие представителя не тождественно его физическому присутствию. -/
def docketKey : String := "Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Недееспособность кредитора при отсутствии представителя"

def inputs : List Input :=
  [hearing docketKey [1,1,0] 10 10 0,
   hearing docketKey [1,1,1] 10 10 0,
   hearing docketKey [1,0,0] 10 10 0,
   hearing docketKey [0,1,0] 10 10 0,
   hearing docketKey [0,1,1] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let incapable := ev.history.2.getD 1 0
  let proxy := ev.history.2.getD 2 0
  let o : Obstacles := ⟨on blocked,false,on incapable,!on proxy,false,false⟩
  depositFor .book2016 .money .notary (.legal o)

def separate (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let incapable := ev.history.2.getD 1 0
  let proxy := ev.history.2.getD 2 0
  paidIf (on blocked && (incapable==1 && proxy==0))

def balance (ev : Input) (sheet : Record) : Bool :=
  let blocked := ev.history.2.getD 0 0
  match sheet with
  | [possible,credited,unpaid] =>
    credited+unpaid==100 && credited == possible*100 && possible ≤ blocked
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,0]],[[0,0,100]],[[0,0,100]],[[0,0,100]],[[0,0,100]]] := by
  rw [trial.replay checked]
  rfl
end P072

namespace P073
/- 2.24/1/3 · 106:30 · Obligations.Audit.BookLodgeTrace.cause
Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Две версии адресата при очевидном споре
Сарбаш, один законный случай невозможности исполнения.
Из гл. 1 § 3 первая версия 20, конкурирующая запись может её повторить. Очевидность оценена независимо. Других препятствий нет, все требования к денежному внесению нотариусу соблюдены.
Поля фактов · blocked:препятствие исполнению;other:вторая запись;plain:очевидность
Поля ведомости · possible:обычный депозит;credited:учтено;unpaid:не покрыто внесением
Разные записи нужны, но скрытого сомнения мало. Отказ по этой ветви не устанавливает адресата.
Очевидность не доказывается простым подсчётом версий. Её квалификация проверяется как отдельный факт. -/
def docketKey : String := "Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Две версии адресата при очевидном споре"

def inputs : List Input :=
  [hearing docketKey [1,21,1] 10 10 0,
   hearing docketKey [1,20,1] 10 10 0,
   hearing docketKey [1,21,0] 10 10 0,
   hearing docketKey [0,21,1] 10 10 0,
   hearing docketKey [0,20,1] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let other := ev.history.2.getD 1 0
  let plain := ev.history.2.getD 2 0
  let o : Obstacles := ⟨on blocked,false,false,false,other != 20 && on plain,false⟩
  depositFor .book2016 .money .notary (.legal o)

def separate (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let other := ev.history.2.getD 1 0
  let plain := ev.history.2.getD 2 0
  paidIf (on blocked && (other==21 && on plain))

def balance (ev : Input) (sheet : Record) : Bool :=
  let blocked := ev.history.2.getD 0 0
  match sheet with
  | [possible,credited,unpaid] =>
    credited+unpaid==100 && credited == possible*100 && possible ≤ blocked
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,0]],[[0,0,100]],[[0,0,100]],[[0,0,100]],[[0,0,100]]] := by
  rw [trial.replay checked]
  rfl
end P073

namespace P074
/- 2.24/1/4 · 106:42 · Obligations.Audit.BookLodgeTrace.cause
Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Уклонение или иная просрочка получателя
Сарбаш, один законный случай невозможности исполнения.
Случаи квалифицированы раздельно, в том числе после проверки полномочий. Других препятствий нет, все требования к денежному внесению нотариусу соблюдены.
Поля фактов · blocked:препятствие исполнению;evasion:уклонение;late:иная просрочка
Поля ведомости · possible:обычный депозит;credited:учтено;unpaid:не покрыто внесением
Иного вида просрочки достаточно при невозможности исполнения. Два признака вместе не удваивают покрытие.
Причина и доказанность просрочки не выводятся из самого факта невручения. -/
def docketKey : String := "Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Уклонение или иная просрочка получателя"

def inputs : List Input :=
  [hearing docketKey [1,0,1] 10 10 0,
   hearing docketKey [1,0,0] 10 10 0,
   hearing docketKey [1,1,0] 10 10 0,
   hearing docketKey [1,1,1] 10 10 0,
   hearing docketKey [0,0,1] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let evasion := ev.history.2.getD 1 0
  let late := ev.history.2.getD 2 0
  let o : Obstacles := ⟨on blocked,false,false,false,false,on evasion || on late⟩
  depositFor .book2016 .money .notary (.legal o)

def separate (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let evasion := ev.history.2.getD 1 0
  let late := ev.history.2.getD 2 0
  paidIf (on blocked && (evasion+late>0))

def balance (ev : Input) (sheet : Record) : Bool :=
  let blocked := ev.history.2.getD 0 0
  match sheet with
  | [possible,credited,unpaid] =>
    credited+unpaid==100 && credited == possible*100 && possible ≤ blocked
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,0]],[[0,0,100]],[[1,100,0]],[[1,100,0]],[[0,0,100]]] := by
  rw [trial.replay checked]
  rfl
end P074

namespace P075
/- 2.24/1.1 · 107:23 · Obligations.Audit.BookLodgeTrace.route_iff
Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Договорное основание внесения
0 вывод книги о договорной оговорке, 1 выделенная в проекте более поздняя редакция.
Предмет 1 деньги, 2 бумаги, 3 иная движимая вещь. Место 0 нотариус, 1 уполномоченный суд. При отсутствии оговорки нет законных препятствий.
Поля фактов · assetId:предмет;venueId:орган;agreement:пункт договора;mode:редакция
Поля ведомости · possible:обычный депозит;credited:учтено;unpaid:не покрыто внесением
В договорной ветви место и предмет ограничивают допуск даже при оговорке. Смена редакции прекращает применение этой формулы.
Совместное заявление об эскроу является отдельным основанием и не подставляется вместо договорной оговорки. -/
def docketKey : String := "Должник 10, кредитор 20, обязательство 7 на 100 единиц. Иных платежей нет. Место и применимые обстоятельства привязаны к нему. Внесение в день 5 · Договорное основание внесения"

def inputs : List Input :=
  [hearing docketKey [1,0,1] 10 10 0,
   hearing docketKey [1,1,1] 10 10 0,
   hearing docketKey [1,0,0] 10 10 0,
   hearing docketKey [2,0,1] 10 10 0,
   hearing docketKey [3,0,1] 10 10 0,
   hearing docketKey [1,0,1] 10 10 1,
   hearing docketKey [2,0,1] 10 10 1]

def actual (ev : Input) : Outcomes :=
  let assetId := ev.history.2.getD 0 0
  let venueId := ev.history.2.getD 1 0
  let agreement := ev.history.2.getD 2 0
  let mode := ev.reading
  let v := venueOf venueId
  let b : Basis := if on agreement then .contractualClause else .legal {}
  depositFor (if on mode then .sinceJune2018 else .book2016) (what assetId) v b

def separate (ev : Input) : Outcomes :=
  let assetId := ev.history.2.getD 0 0
  let venueId := ev.history.2.getD 1 0
  let agreement := ev.history.2.getD 2 0
  let mode := ev.reading
  paidIf (mode==0 && agreement==1 && venueId==0 && assetId<3)

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [possible,credited,unpaid] =>
    credited+unpaid==100 && credited == possible*100
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,0]],[[0,0,100]],[[0,0,100]],[[1,100,0]],[[0,0,100]],[[0,0,100]],[[0,0,100]]] := by
  rw [trial.replay checked]
  rfl
end P075

end Obligations.Audit.Trial272.DepositRoute
