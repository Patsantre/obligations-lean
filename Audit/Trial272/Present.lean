import Audit.Trial272.Kernel
import Audit.BookDispatchTests
import Audit.BookDispatchUncertain
import Audit.BookFilingDeadline
import Audit.BookFilingExample

namespace Obligations.Audit.Trial272.Present
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.Presentation
def stampCode (x : Except Commencement.Issue Bool) : Nat := match x with
  | .ok b => bit b
  | .error .orderUnknown => 2
  | _ => 9

namespace P133
/- 3.17/§ · 182:36 · Obligations.Audit.BookDispatch.precise
Банк, фонд и документ «г». В каждой строке один и тот же документ. Исследуется доступ к проверке выплаты, другие препятствия вынесены за пределы расчёта · Порядок отправки и вызова при неизвестном времени
Сарбаш об отправке. Старое правило Stamp.reached и строгая реконструкция для разных событий приведены раздельно.
Отправка в день 14 и другой акт предъявления. Метка 9 означает неизвестное место внутри дня, включая возможность нулевого момента. Для точного времени сверяем открытие по журналу выдачи.
Поля фактов · issued:момент отправки;called:момент вызова;cut:день вызова
Поля ведомости · strict:строго 2 открыто;legacy:старое 2 открыто;low:минимум предела;high:максимум предела
При точном совпадении отправка уже состоялась. Две отдельные неизвестные метки в том же дне оставляют 0 и 400 возможными. Исходная ветвь считает отправку состоявшейся.
Верхняя оценка обозначает возможность действия гарантии, не присуждение денег. Это различие семантики часов, не два решения при одной трактовке. -/
def docketKey : String := "Банк, фонд и документ «г». В каждой строке один и тот же документ. Исследуется доступ к проверке выплаты, другие препятствия вынесены за пределы расчёта · Порядок отправки и вызова при неизвестном времени"

def inputs : List Input :=
  [hearing docketKey [2,2] 14 15 0,
   hearing docketKey [2,1] 14 15 0,
   hearing docketKey [2,3] 14 15 0,
   hearing docketKey [2,9] 14 15 0,
   hearing docketKey [9,9] 14 15 0,
   hearing docketKey [9,1] 14 15 0,
   hearing docketKey [9,9] 15 15 0,
   hearing docketKey [9,9] 13 15 0,
   hearing docketKey [0,9] 14 15 0]

def actual (ev : Input) : Outcomes :=
  let issued := ev.history.2.getD 0 0
  let called := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let a : Commencement.Stamp := ⟨14,if issued==9 then none else some issued⟩
  let b : Commencement.Stamp := ⟨cut,if called==9 then none else some called⟩
  let k := stampCode (BookDispatch.strict a b)
  let legacy := stampCode (a.reached (.forEvent cut b.ordinal))
  let agrees := if cut==14 && issued<9 && called<9 then
      match BookDispatch.opened issued called .dispatched .dispatch with
      | .ok z => bit z.isSome==k
      | _ => false
    else true
  if agrees then one [k,legacy,400*bit (k==1),400*bit (k>0)] else []

def separate (ev : Input) : Outcomes :=
  let issued := ev.history.2.getD 0 0
  let called := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let yes := cut>14 || (cut==14 && (issued==0 || (called<9 && issued≤called)))
  let no := cut<14 || (cut==14 && issued<9 && called<9 && issued>called)
  let status := if yes then 1 else if no then 0 else 2
  one [status,if issued==9 && called==9 && cut==14 then 1 else status,bit yes*400,400-400*bit no]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [strict,_,low,high] =>
    low≤high && high≤400 && (strict==2 || low==high)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,400,400]],[[0,0,0,0]],[[1,1,400,400]],[[2,2,0,400]],[[2,1,0,400]],[[2,2,0,400]],[[1,1,400,400]],[[0,0,0,0]],[[1,1,400,400]]] := by
  rw [trial.replay checked]
  rfl

theorem unknownPair : BookDispatch.strict ⟨14,none⟩ ⟨14,none⟩ = .error .orderUnknown ∧
    (Commencement.Stamp.mk 14 none).reached (.undatedOrder 14) = .ok true :=
  ⟨rfl,rfl⟩
end P133

namespace P134
/- 3.18/1 · 183:24 · Obligations.Audit.BookFiling.corrected
Банк, фонд и документ «г». В каждой строке один и тот же документ. Исследуется доступ к проверке выплаты, другие препятствия вынесены за пределы расчёта · Обязательный акт и дополнительное пояснение
Сарбаш о документах и основании вызова. Реконструкция общей причины дефекта при спорной связи двух отправлений.
Пояснение содержит основание, но оно другого вида, чем требуемый акт. Связь 0 только вместе, 1 допускаются дополнения, 2 неясно. Документы различаются по виду.
Поля фактов · actDoc:акт в основном;ground:основание в тексте;links:связь
Поля ведомости · reason:1 собрано 2 акт 3 основание 4 связь открыта;proceed:можно рассмотреть
Самостоятельно письмо не раскрывает основания. С пояснением остаётся отсутствие акта. После добавления акта при неясной связи решение зависит от этой связи.
Вопрос достаточности доказательств фактического неплатежа отличается от формальной комплектности. -/
def docketKey : String := "Банк, фонд и документ «г». В каждой строке один и тот же документ. Исследуется доступ к проверке выплаты, другие препятствия вынесены за пределы расчёта · Обязательный акт и дополнительное пояснение"

def inputs : List Input :=
  [hearing docketKey [0,0,2] 14 14 0,
   hearing docketKey [1,0,2] 14 14 0,
   hearing docketKey [0,0,0] 14 14 0,
   hearing docketKey [0,0,1] 14 14 0,
   hearing docketKey [1,0,1] 14 14 0,
   hearing docketKey [1,0,0] 14 14 0,
   hearing docketKey [1,1,2] 14 14 0,
   hearing docketKey [0,1,2] 14 14 0]

def actual (ev : Input) : Outcomes :=
  let actDoc := ev.history.2.getD 0 0
  let ground := ev.history.2.getD 1 0
  let links := ev.history.2.getD 2 0
  let base := BookFiling.filing
  let f := {base with main := {base.main with annexes := if on actDoc then [⟨"акт",.original,some true,[]⟩] else []}, bodyStates := if on ground then [base.ground] else []}
  let p := BookFiling.policy (if links==0 then .together else if links==1 then .linked else .unresolved)
  match f.inspect p BookFiling.cut with
  | .ok (.defective (.missing "акт")) => one [2,0]
  | .ok (.defective .ground) => one [3,0]
  | .ok (.assembled _) => one [1,1]
  | .error .supplementScope => one [4,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let actDoc := ev.history.2.getD 0 0
  let ground := ev.history.2.getD 1 0
  let links := ev.history.2.getD 2 0
  if ground+links==0 then one [3,0] else if actDoc==0 then one [2,0] else if links==2 && ground==0 then one [4,0] else one [1,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  let actDoc := ev.history.2.getD 0 0
  match sheet with
  | [reason,proceed] =>
    proceed==bit (reason==1) && proceed≤actDoc
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,0]],[[4,0]],[[3,0]],[[2,0]],[[1,1]],[[3,0]],[[1,1]],[[2,0]]] := by
  rw [trial.replay checked]
  rfl
end P134

namespace P135
/- 3.18/2 · 184:22 · Obligations.Audit.BookFiling.timely
Банк, фонд и документ «г». В каждой строке один и тот же документ. Исследуется доступ к проверке выплаты, другие препятствия вынесены за пределы расчёта · Предъявление до закрытия последнего дня
Сарбаш о предъявлении в срок. Оговорка о получении и внутридневная граница заданы отдельно.
Последний день 15. При наличии специальной границы допустим момент 2 включительно. Письмо получено в день 16. Остальные проверки пройдены.
Поля фактов · sent:день отправки;slot:момент;bound:ограничение внутри дня;receipt:считать получение
Поля ведомости · filing:юридический день;timely:своевременно;cap:доступная сумма по сроку
Точная граница проходит. Момент 3 поздний только в последний день при специальном ограничении. При требовании получения вызов опоздал.
Сумма 400 отражает прохождение временного условия при прочих выполненных требованиях. Фактическая выплата не внесена. -/
def docketKey : String := "Банк, фонд и документ «г». В каждой строке один и тот же документ. Исследуется доступ к проверке выплаты, другие препятствия вынесены за пределы расчёта · Предъявление до закрытия последнего дня"

def inputs : List Input :=
  [hearing docketKey [15,2,1,0] 16 16 0,
   hearing docketKey [15,3,1,0] 16 16 0,
   hearing docketKey [15,3,0,0] 16 16 0,
   hearing docketKey [14,3,1,0] 16 16 0,
   hearing docketKey [16,2,1,0] 16 16 0,
   hearing docketKey [15,2,1,1] 16 16 0,
   hearing docketKey [14,3,1,1] 16 16 0]

def actual (ev : Input) : Outcomes :=
  let sent := ev.history.2.getD 0 0
  let slot := ev.history.2.getD 1 0
  let bound := ev.history.2.getD 2 0
  let receipt := ev.history.2.getD 3 0
  let p : Policy String := {deadline := if on receipt then .receipt else .dispatch,lastOrdinal := if on bound then some 2 else none}
  let tx : Times := ⟨⟨sent,slot⟩,.atTime ⟨16,4⟩⟩
  match tx.filed p.deadline with
  | .atTime u =>
    let k := match p.atFiling 15 u tx.arrived with
      | .complete .. => 400
      | _ => 0
    one [u.day,bit (p.withinDeadline 15 u),k]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let sent := ev.history.2.getD 0 0
  let slot := ev.history.2.getD 1 0
  let bound := ev.history.2.getD 2 0
  let receipt := ev.history.2.getD 3 0
  let day := if on receipt then 16 else sent
  let ok := bit (day<15 || (day==15 && (bound==0 || slot≤2)))
  one [day,ok,400*ok]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [filing,timely,cap] =>
    cap==timely*400 && (filing≤15 || timely==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[15,1,400]],[[15,0,0]],[[15,1,400]],[[14,1,400]],[[16,0,0]],[[16,0,0]],[[16,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P135

end Obligations.Audit.Trial272.Present
