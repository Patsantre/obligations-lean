import Audit.Trial272.Kernel
import Audit.BookMixedRiskTests
import Audit.CreditorFaultConsistency

namespace Obligations.Audit.Trial272.SharedFault
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages CreditorConduct BookMixedRisk

namespace P238
/- 5.13/1 · 292:42 · Obligations.Audit.CreditorFaultConsistency.power_and_amount
По эпизоду 3 договора 1 кредитор 5 потребовал с должника 4 возмещения одной потери 100. Оценка по состоянию на 3, исследование окончено 4, акт доступен с 5. Проверяется корректность принятого акта, сумма усмотрения самостоятельно не назначается. · Предыдущий вычет и дополнительное снижение
Сарбаш об обязательном и возможном снижении. Проект учитывает ранее исключённую часть той же статьи.
В специальном расчёте уже исключена часть потерь. В акте указана база до этого исключения. 1 общий вклад, 2 непринятие мер к уменьшению вреда.
Поля фактов · prior:вычтено ранее;orderN:предписано оставить;reasonN:основание;seen:известно по
Поля ведомости · powerN:1 обязательно 2 усмотрение;status:0 расчёт 1 нет акта 2 конфликт;credit:дополнительное снижение;due:итог
При 20 уже исключённых и 60 оставленных дополнительно вычитается 20. Сохранение 100 при обязательном снижении конфликтует с основанием.
В строках конфликта и отсутствия акта суммы не определены. Положительный вывод не доказывает справедливость размера снижения. -/
def docketKey : String := "По эпизоду 3 договора 1 кредитор 5 потребовал с должника 4 возмещения одной потери 100. Оценка по состоянию на 3, исследование окончено 4, акт доступен с 5. Проверяется корректность принятого акта, сумма усмотрения самостоятельно не назначается. · Предыдущий вычет и дополнительное снижение"

def inputs : List Input :=
  [hearing docketKey [20,60,1] 4 7 0,
   hearing docketKey [20,60,1] 4 4 0,
   hearing docketKey [0,60,1] 4 7 0,
   hearing docketKey [40,60,1] 4 7 0,
   hearing docketKey [41,60,1] 4 7 0,
   hearing docketKey [0,100,1] 4 7 0,
   hearing docketKey [0,100,2] 4 7 0,
   hearing docketKey [20,60,2] 4 7 0]

def actual (ev : Input) : Outcomes :=
  let prior := ev.history.2.getD 0 0
  let orderN := ev.history.2.getD 1 0
  let reasonN := ev.history.2.getD 2 0
  let r := review (if reasonN==1 then shared else omitted) 100 orderN
  let a := if r.power ev.knownThrough == .mustReduce then 1 else if r.power ev.knownThrough == .mayReduce then 2 else 0
  let n := 100-prior
  match r.deduction event 7 ev.cut ev.knownThrough n prior with
  | .ok x => one [a,0,x,n-x]
  | .error (.factNeeded 6) => one [a,1,0,0]
  | .error (.conflictingEntry 6) => one [a,2,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let prior := ev.history.2.getD 0 0
  let orderN := ev.history.2.getD 1 0
  let reasonN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  if seen<5 then one [reasonN,1,0,0] else if prior+orderN>100 || (reasonN==1 && orderN==100)
  then one [reasonN,2,0,0] else one [reasonN,0,100-orderN-prior,orderN]

def balance (ev : Input) (sheet : Record) : Bool :=
  let prior := ev.history.2.getD 0 0
  let reasonN := ev.history.2.getD 2 0
  match sheet with
  | [powerN,status,credit,due] =>
    powerN==reasonN && (if status==0 then prior+credit+due==100 else due+credit==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,20,60]],[[1,1,0,0]],[[1,0,40,60]],[[1,0,0,60]],[[1,2,0,0]],[[1,2,0,0]],[[2,0,0,100]],[[2,0,20,60]]] := by
  rw [trial.replay checked]
  rfl
end P238

namespace P239
/- 5.13/2 · 294:36 · Obligations.Audit.BookMixedRisk.mandatory
По эпизоду 3 договора 1 кредитор 5 потребовал с должника 4 возмещения одной потери 100. Оценка по состоянию на 3, исследование окончено 4, акт доступен с 5. Проверяется корректность принятого акта, сумма усмотрения самостоятельно не назначается. · Действие поведения кредитора при предпринимательском риске
Сарбаш о совместном вкладе при разных основаниях ответственности. Витрина судебного акта из модели.
Установлен общий вклад и виновное поведение кредитора. Вина должника проверяется независимо от этого. Уплата датирована 6.
Поля фактов · biz:предприниматель;care:все меры;orderN:остаток по акту;paidN:платёж
Поля ведомости · invalid:ошибка акта;deduction:снижено;due:к взысканию;claim:обязанность
При обычной вине и при риске предпринимателя вычет 30 и платёж 10 дают один остаток 60. При доказанной заботливости вне бизнеса ответственности в этом деле нет.
Совпадение суммы при двух основаниях объясняется одинаковой потерей и одним актом. Обязательное снижение отдельно проверено на границе 100. -/
def docketKey : String := "По эпизоду 3 договора 1 кредитор 5 потребовал с должника 4 возмещения одной потери 100. Оценка по состоянию на 3, исследование окончено 4, акт доступен с 5. Проверяется корректность принятого акта, сумма усмотрения самостоятельно не назначается. · Действие поведения кредитора при предпринимательском риске"

def inputs : List Input :=
  [hearing docketKey [1,1,70,10] 7 7 0,
   hearing docketKey [0,1,70,10] 7 7 0,
   hearing docketKey [0,0,70,10] 7 7 0,
   hearing docketKey [1,0,70,10] 7 7 0,
   hearing docketKey [1,1,70,70] 7 7 0,
   hearing docketKey [1,1,100,10] 7 7 0,
   hearing docketKey [1,1,50,10] 7 7 0,
   hearing docketKey [0,0,50,10] 7 7 0]

def actual (ev : Input) : Outcomes :=
  let biz := ev.history.2.getD 0 0
  let care := ev.history.2.getD 1 0
  let orderN := ev.history.2.getD 2 0
  let paidN := ev.history.2.getD 3 0
  match run (on biz) (on care) shared 100 orderN paidN with
  | [1] => one [1,0,0,0]
  | [0,r,d,y] => one [0,r,d,y]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let biz := ev.history.2.getD 0 0
  let care := ev.history.2.getD 1 0
  let orderN := ev.history.2.getD 2 0
  let paidN := ev.history.2.getD 3 0
  if biz==0 && care==1 then one [0,0,0,0] else if orderN==100 then one [1,0,0,0]
  else one [0,100-orderN,orderN-paidN,bit (orderN>paidN)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let orderN := ev.history.2.getD 2 0
  match sheet with
  | [invalid,deduction,due,claim] =>
    (due>0)==(claim==1) && due+deduction≤100 && (invalid==0 || (orderN==100 && due==0))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,30,60,1]],[[0,0,0,0]],[[0,30,60,1]],[[0,30,60,1]],[[0,30,0,0]],[[1,0,0,0]],[[0,50,40,1]],[[0,50,40,1]]] := by
  rw [trial.replay checked]
  rfl
end P239

end Obligations.Audit.Trial272.SharedFault
