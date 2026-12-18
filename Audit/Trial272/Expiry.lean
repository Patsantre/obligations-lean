import Audit.Trial272.Kernel
import Audit.BookDischargeConditions
import Audit.BookDischargeTests
import Audit.BookFillChargesCases

namespace Obligations.Audit.Trial272.Expiry
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Surety Surety.Change
def standingCode (s : Standing) := match s with
  | .continues => 1
  | .awaitingConsent => 2
  | .ended => 0

namespace P116
/- 3.12/4 · 164:27 · Obligations.Audit.BookDischarge.succession_cases
Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Смена лица и судьба основного долга 70
Сарбаш, смерть и реорганизация сами по себе не прекращают поручительство. Личный характер рассматриваем отдельно.
Событие в день 3. Вид 1 смерть, 2 реорганизация, 3 перевод с получением согласия в день 7 после границы 6. Должник 1, преемник 2. У наследника имущество 40.
Поля фактов · event:вид;personal:личный долг умершего;prior:потрачено из наследства;cut:день
Поля ведомости · debtor:актуальное лицо;state:0 конец 1 действует 2 ждём;due:предел П;liable:к взысканию с должника
При смерти с переходящим долгом П отвечает в пределах 70, наследник в пределах 40 за вычетом прежнего расхода. Прекращение личного долга снимает обе суммы.
Два предела по одному долгу не складываются. Для нескольких наследников решение не выводится. -/
def docketKey : String := "Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Смена лица и судьба основного долга 70"

def inputs : List Input :=
  [hearing docketKey [1,0,0] 7 7 0,
   hearing docketKey [1,1,0] 7 7 0,
   hearing docketKey [2,0,0] 7 7 0,
   hearing docketKey [3,0,0] 7 7 0,
   hearing docketKey [3,0,0] 6 7 0,
   hearing docketKey [1,0,10] 7 7 0,
   hearing docketKey [1,0,0] 2 7 0]

def actual (ev : Input) : Outcomes :=
  let event := ev.history.2.getD 0 0
  let personal := ev.history.2.getD 1 0
  let prior := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let s : Succession Nat := match event with
    | 1 => .death 3 ⟨2,40,prior⟩ (!on personal)
    | 2 => .reorganization 3 2
    | _ => .debtTransfer (BookDischarge.transfer 7)
  let p := s.atDay 1 cut
  one [p.debtor,standingCode p.standing,70*bit (p.standing == .continues),min 70 (p.estateCap.getD 70)]

def separate (ev : Input) : Outcomes :=
  let event := ev.history.2.getD 0 0
  let personal := ev.history.2.getD 1 0
  let prior := ev.history.2.getD 2 0
  let cut := ev.cut.day
  if cut<3 then one [1,1,70,70] else
  let active := event==2 || (event==1 && personal==0)
  one [2,if active then 1 else if event==3 && cut≤6 then 2 else 0,70*bit active,if event==1 then (40-prior)*(1-personal) else 70]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [debtor,state,due,liable] =>
    liable≤70 && due==70*bit (state==1) && (cut<3 || debtor==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,1,70,40]],[[2,0,0,0]],[[2,1,70,70]],[[2,0,0,70]],[[2,2,0,70]],[[2,1,70,30]],[[1,1,70,70]]] := by
  rw [trial.replay checked]
  rfl
end P116

namespace P117
/- 3.12/5 · 165:5 · Obligations.Audit.BookDischarge.refusal_persists
Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Надлежащее предложение в счёт взноса 7 и отказ
Сарбаш. Проверяется прекращение именно данного поручительства и устойчивость результата.
Должник 1, кредитор 2, П 3. Денежное предложение в день 4, отказ в 5. Остальные условия предложения соблюдены. До отказа П отвечает за 70.
Поля фактов · actor:кто предложил;recipient:адресат;cash:предложено;part:взнос отказа;cut:день
Поля ведомости · ended:прекратилось;claim:к П;later:прекратилось к 9
Отказ действует с 5 и сохраняется далее. Предложение от любого из Д или П достаточно, но сумма 69 и чужой взнос не подходят.
Квалификация частичного предложения как самостоятельного надлежащего здесь не допущена. Права при просрочке кредитора имеют отдельный расчёт. -/
def docketKey : String := "Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Надлежащее предложение в счёт взноса 7 и отказ"

def inputs : List Input :=
  [hearing docketKey [1,2,70,7] 5 9 0,
   hearing docketKey [1,2,69,7] 5 9 0,
   hearing docketKey [3,2,70,7] 5 9 0,
   hearing docketKey [4,2,70,7] 5 9 0,
   hearing docketKey [1,3,70,7] 5 9 0,
   hearing docketKey [1,2,70,8] 5 9 0,
   hearing docketKey [1,2,70,7] 4 9 0,
   hearing docketKey [1,2,70,7] 9 9 0]

def actual (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let recipient := ev.history.2.getD 1 0
  let cash := ev.history.2.getD 2 0
  let part := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let r : Refusal Nat := ⟨actor,recipient,4,5,.money cash 70,true,some part⟩
  let z := r.ends 1 2 3 7 cut
  one [bit z,if z then 0 else 70,bit (r.ends 1 2 3 7 9)]

def separate (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let recipient := ev.history.2.getD 1 0
  let cash := ev.history.2.getD 2 0
  let part := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let ok := bit (actor !=4 && recipient==2 && cash==70 && part==7)
  let x := ok*bit (cut≥5)
  one [x,70-70*x,ok]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [ended,claim,later] =>
    ended≤later && claim+ended*70==70
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,1]],[[0,70,0]],[[1,0,1]],[[0,70,0]],[[0,70,0]],[[0,70,0]],[[0,70,1]],[[1,0,1]]] := by
  rw [trial.replay checked]
  rfl
end P117

namespace P118
/- 3.12/6 · 165:26 · Obligations.Audit.BookDischarge.dates
Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Судебное обращение за взносом по календарю с 1 января 2024
Сарбаш о годе и двух годах. Календарные операции и вес формы обращения берутся из Deadline и правил главы 2.
Поручительство подписано 01.01.2024, особого срока нет. Вариант 1 — платёж 29.02.2024, 0 — до востребования. Дни указаны от подписания с нуля. День 424 может быть закрыт.
Поля фактов · dated:известна дата;closed:закрыт день 424;filed:день обращения;court:суд
Поля ведомости · last:последний день;years:лет;timely:суд сохраняет
Судебное обращение в день 425 поздно при открытом дне 424 и своевременно при его закрытии. Без даты срока граница на 731.
Ветвь судебного приказа и её поздние исключения сюда не входят. Неофициальное напоминание не является иском. -/
def docketKey : String := "Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Судебное обращение за взносом по календарю с 1 января 2024"

def inputs : List Input :=
  [hearing docketKey [1,0,424,1] 740 740 0,
   hearing docketKey [1,0,425,1] 740 740 0,
   hearing docketKey [1,1,425,1] 740 740 0,
   hearing docketKey [0,0,425,1] 740 740 0,
   hearing docketKey [0,0,731,1] 740 740 0,
   hearing docketKey [0,0,732,1] 740 740 0,
   hearing docketKey [1,0,424,0] 740 740 0]

def actual (ev : Input) : Outcomes :=
  let dated := ev.history.2.getD 0 0
  let closed := ev.history.2.getD 1 0
  let filed := ev.history.2.getD 2 0
  let court := ev.history.2.getD 3 0
  let start := BookDischarge.jan.serial
  let cal : PerformanceTerm.Calendar := {closedDays := if on closed then [start+424] else []}
  let w := Deadline.window cal BookDischarge.jan (if on dated then .dated BookDischarge.feb else .undeterminedOrOnDemand) .absent
  let p := Deadline.Procedure.ordinary (if on court then .court else .informalDemand)
  one [w.last-start,if w.rule == .annual then 1 else 2,bit (p.weight w (start+filed) (start+740) == .confirmed)]

def separate (ev : Input) : Outcomes :=
  let dated := ev.history.2.getD 0 0
  let closed := ev.history.2.getD 1 0
  let filed := ev.history.2.getD 2 0
  let court := ev.history.2.getD 3 0
  let n := 731*(1-dated)+(366+31+27+closed)*dated
  one [n,2-dated,court*bit (filed≤n)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let filed := ev.history.2.getD 2 0
  let court := ev.history.2.getD 3 0
  match sheet with
  | [last,_,timely] =>
    last≤732 && (timely==0 || (court==1 && filed≤last))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[424,1,1]],[[424,1,0]],[[425,1,1]],[[731,2,1]],[[731,2,1]],[[731,2,0]],[[424,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P118

end Obligations.Audit.Trial272.Expiry
