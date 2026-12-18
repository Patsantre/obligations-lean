import Audit.Trial272.Kernel
import Audit.BookExaminationBundle
import Audit.BookExaminationClock
import Audit.BookExaminationNotice
import Audit.BookExaminationTests

namespace Obligations.Audit.Trial272.Review
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation

namespace P136
/- 3.19/1 · 184:44 · Obligations.Audit.BookExamination.immediate
Банк получает вызов фонда в день 13 в первый момент. Участники и требование фиксированы в BookFiling.base. У приложения собственная дата получения · Извещение принципала по поступившему вызову
Сарбаш о сообщении без промедления и копиях. Крайний момент для более позднего действия определяется обстоятельствами.
Приложение получено в 14.1. Сообщение содержит все три действия. День 0 означает отсутствие сообщения. Если граница известна, она равна 13.2 для извещения.
Поля фактов · dayN:день сообщения;slot:момент;correct:назван принципал;bound:граница доказана
Поля ведомости · state:1 своевременно 2 поздно 3 требуются факты;pending:осталось действий;notified:есть извещение
Немедленное сообщение своевременно даже при неизвестной границе. Копия ещё не полученного приложения остаётся отдельной задачей. Более позднее сообщение может закрыть задачи с опозданием.
Для случаев без предельного момента не придуман срок в днях. Позднее исполнение и отсутствие извещения различимы. -/
def docketKey : String := "Банк получает вызов фонда в день 13 в первый момент. Участники и требование фиксированы в BookFiling.base. У приложения собственная дата получения · Извещение принципала по поступившему вызову"

def inputs : List Input :=
  [hearing docketKey [13,1,1,0] 14 14 0,
   hearing docketKey [13,2,1,0] 14 14 0,
   hearing docketKey [13,2,1,1] 14 14 0,
   hearing docketKey [13,1,1,1] 14 14 0,
   hearing docketKey [14,1,1,1] 14 14 0,
   hearing docketKey [13,1,0,0] 14 14 0,
   hearing docketKey [0,1,1,0] 14 14 0,
   hearing docketKey [0,1,1,1] 14 14 0]

def actual (ev : Input) : Outcomes :=
  let dayN := ev.history.2.getD 0 0
  let slot := ev.history.2.getD 1 0
  let correct := ev.history.2.getD 2 0
  let bound := ev.history.2.getD 3 0
  let m := BookExamination.message ⟨dayN,slot⟩ [.notify,.copyRequest,.copyAnnex 1 0]
  let e := {m with principal := if on correct then m.principal else "другой"}
  let history := if on dayN then [e] else []
  match noticeToPrincipal (BookExamination.data (some true) 14 false) BookFiling.base.main.demand history ⟨14,2⟩ with
  | .ok r =>
    match r.duties.find? (fun u => u.action == .notify) with
    | some x =>
      let p := x.promptness ⟨14,2⟩ (if on bound then some ⟨13,2⟩ else none)
      let n := match p with | .timely => 1 | .late => 2 | .needsFacts => 3 | _ => 9
      one [n,(r.duties.filter (fun u => u.doneAt.isNone)).length,bit x.doneAt.isSome]
    | none => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let dayN := ev.history.2.getD 0 0
  let slot := ev.history.2.getD 1 0
  let correct := ev.history.2.getD 2 0
  let bound := ev.history.2.getD 3 0
  let arrived := dayN>0 && correct==1
  let immediate := arrived && dayN==13 && slot==1
  let status := if immediate then 1 else if bound==0 then 3 else if arrived && dayN==13 then 1 else 2
  one [status,if !arrived then 3 else bit (dayN<14),bit arrived]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [state,pending,notified] =>
    pending≤3 && (notified==1 || pending==3) && (state !=1 || notified==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1]],[[3,1,1]],[[1,1,1]],[[1,1,1]],[[2,0,1]],[[3,3,0]],[[3,3,0]],[[2,3,0]]] := by
  rw [trial.replay checked]
  rfl
end P136

namespace P137
/- 3.19/2 · 185:34 · Obligations.Audit.BookExamination.clause
Банк получает вызов фонда в день 13 в первый момент. Участники и требование фиксированы в BookFiling.base. У приложения собственная дата получения · Предельный срок проверки полного комплекта
Сарбаш о сроке рассмотрения. Правило переноса нерабочего дня из главы 2 применяется к окну проверки.
Получение комплекта в день 14. Без условия проверка занимает пять дней. По календарю может быть закрыт день 19. Решение банка принято в день 20.
Поля фактов · clause:есть условие;span:дней;closed:19 закрыт
Поля ведомости · valid:допустимость;first:начало;last:конец;late:опоздание
При пяти днях решение 20 запоздало на день, кроме переноса с закрытого 19. Условия 0 и 31 выходят за допустимый диапазон. Условие 30 допустимо.
Недопустимость условия не конвертируется автоматически в законный срок. Без оговорки служебное число дней не участвует. -/
def docketKey : String := "Банк получает вызов фонда в день 13 в первый момент. Участники и требование фиксированы в BookFiling.base. У приложения собственная дата получения · Предельный срок проверки полного комплекта"

def inputs : List Input :=
  [hearing docketKey [1,5,0] 20 20 0,
   hearing docketKey [1,0,0] 20 20 0,
   hearing docketKey [1,1,0] 20 20 0,
   hearing docketKey [1,30,0] 20 20 0,
   hearing docketKey [1,31,0] 20 20 0,
   hearing docketKey [1,5,1] 20 20 0,
   hearing docketKey [0,5,0] 20 20 0,
   hearing docketKey [0,31,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let span := ev.history.2.getD 1 0
  let closed := ev.history.2.getD 2 0
  let d := if on clause then some span else none
  let c : PerformanceTerm.Calendar := {closedDays := if on closed then [19] else []}
  match reviewWindow d c ⟨14,1⟩ with
  | .error (.reviewClause _) => one [0,0,0,0]
  | .ok w => one [1,w.first,w.last,bit (w.last<20)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let span := ev.history.2.getD 1 0
  let closed := ev.history.2.getD 2 0
  let n := if clause==0 then 5 else span
  let endDay := 14+n+bit (n==5 && on closed)
  if n==0 || n>30 then one [0,0,0,0] else one [1,15,endDay,bit (endDay<20)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [valid,first,last,late] =>
    first==15*valid && first≤last && late≤valid
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,15,19,1]],[[0,0,0,0]],[[1,15,15,1]],[[1,15,44,0]],[[0,0,0,0]],[[1,15,20,0]],[[1,15,19,1]],[[1,15,19,1]]] := by
  rw [trial.replay checked]
  rfl
end P137

namespace P138
/- 3.19/3 · 186:26 · Obligations.Audit.BookExamination.robust
Банк получает вызов фонда в день 13 в первый момент. Участники и требование фиксированы в BookFiling.base. У приложения собственная дата получения · Спор об отправленном вместе с вызовом приложении
Реконструкция устойчивого начала срока. Оцениваем оба допустимых состава комплекта до выбора единственной даты.
Приложение связано с вызовом. Признак 0 отдельное, 1 сопровождает, 2 неизвестно. Поле empty показывает пустой конверт. Время проверки пять дней.
Поля фактов · together:сопровождает;arrival:дата приложения;empty:пусто
Поля ведомости · stable:устойчиво;lower:ранний конец;upper:поздний конец;fixedEnd:установленный конец
Неизвестная связь с непустым приложением дня 14 оставляет концы срока 18 и 19. При одновременном прибытии либо пустом конверте результат устойчив.
Открытое окончание помечено нулём. Вопрос о связи письма решается отдельно по доказательствам. -/
def docketKey : String := "Банк получает вызов фонда в день 13 в первый момент. Участники и требование фиксированы в BookFiling.base. У приложения собственная дата получения · Спор об отправленном вместе с вызовом приложении"

def inputs : List Input :=
  [hearing docketKey [1,14,0] 18 18 0,
   hearing docketKey [0,14,0] 18 18 0,
   hearing docketKey [2,14,0] 18 18 0,
   hearing docketKey [2,13,0] 18 18 0,
   hearing docketKey [2,14,1] 18 18 0,
   hearing docketKey [2,16,0] 18 18 0,
   hearing docketKey [1,16,0] 18 18 0]

def actual (ev : Input) : Outcomes :=
  let together := ev.history.2.getD 0 0
  let arrival := ev.history.2.getD 1 0
  let empty := ev.history.2.getD 2 0
  let accompanying := match together with | 0 => some false | 1 => some true | _ => none
  let f := BookExamination.data accompanying arrival (on empty)
  let raw := ((f.caseData.filings.getD []).getD 0 BookFiling.base)
  match BookExamination.bundle raw ⟨18,3⟩ with
  | .ok b =>
    let atEnd := fun a => match a with | Arrival.atTime x => x.day+5 | _ => 99
    let last := match BookExamination.days f with
      | .ok (some (_,_,n)) => n
      | .error .enclosuresUnproved => 0
      | _ => 99
    one [bit (BookExamination.actual b == BookExamination.possible b),atEnd (BookExamination.actual b),atEnd (BookExamination.possible b),last]
  | .error _ => []

def separate (ev : Input) : Outcomes :=
  let together := ev.history.2.getD 0 0
  let arrival := ev.history.2.getD 1 0
  let empty := ev.history.2.getD 2 0
  let extra := (arrival-13)*(1-empty)
  let x := 18+bit (together==1)*extra
  let y := 18+bit (together>0)*extra
  one [bit (x==y),x,y,x*bit (x==y)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [stable,lower,upper,fixedEnd] =>
    lower≤upper && stable==bit (lower==upper) && fixedEnd==lower*stable
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,19,19,19]],[[1,18,18,18]],[[0,18,19,0]],[[1,18,18,18]],[[1,18,18,18]],[[0,18,21,0]],[[1,21,21,21]]] := by
  rw [trial.replay checked]
  rfl
end P138

end Obligations.Audit.Trial272.Review
