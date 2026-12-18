import Audit.Trial272.Kernel
import Audit.BookDischargeConditions
import Audit.BookDischargeParts
import Audit.BookDischargeSuccession
import Audit.BookDischargeTests
import Audit.BookFillChargesCases

namespace Obligations.Audit.Trial272.Discharge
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

namespace P113
/- 3.12/1 · 158:36 · Obligations.Audit.BookDischarge.liquidation
Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Судебное требование К к П по поставке, ликвидация Д
Сарбаш, заявление до ликвидации. Реконструкция относительного времени и суммы после частичного обеспечения.
Цена 2100, покрыто 1400, погашение Д в день 2 по необеспеченной части в первую очередь. Ликвидация в день 6. Совпадение моментов не даёт порядка событий.
Поля фактов · paid:уплата Д;filing:день иска;qty:предъявлено;correct:П ответчик
Поля ведомости · remaining:остаток покрытия перед ликвидацией;survives:сохранилось против П;unknown:порядок открыт
Сохраняется меньшая из предъявленной и покрытой частей только по своевременному иску к П. При полном платеже спор о времени не меняет нулевой результат.
Ноль при неизвестной очередности не является отказом в иске. Проверен один иск без последующих платежей. -/
def docketKey : String := "Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Судебное требование К к П по поставке, ликвидация Д"

def inputs : List Input :=
  [hearing docketKey [500,5,1400,1] 8 8 0,
   hearing docketKey [500,7,1400,1] 8 8 0,
   hearing docketKey [500,6,1400,1] 8 8 0,
   hearing docketKey [500,5,1400,0] 8 8 0,
   hearing docketKey [1200,5,1400,1] 8 8 0,
   hearing docketKey [1200,5,500,1] 8 8 0,
   hearing docketKey [2100,5,1400,1] 8 8 0,
   hearing docketKey [2100,6,1400,1] 8 8 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let filing := ev.history.2.getD 1 0
  let qty := ev.history.2.getD 2 0
  let correct := ev.history.2.getD 3 0
  let base := BookFill.ChargeTests.loan
  let f := {base with terms := {base.terms with totalPaymentLimit := some 1400}, journal := [⟨"поставка",2,.principal,paid,none⟩]}
  let suit := {BookFill.ChargeTests.suit with atTime := ⟨filing,0⟩, principalClaimed := qty, respondent := if on correct then "П" else "иное"}
  let pre := BookDischarge.reduce ⟨1400,700⟩ .unsecuredFirst [paid]
  match creditorClaims f 8 (.debtorLiquidated ⟨6,0⟩) [suit] with
  | .ok ⟨none,some ⟨"П","К",.perform n⟩⟩ => one [pre.secured,n,0]
  | .ok ⟨none,none⟩ => one [pre.secured,0,0]
  | .error .simultaneousEvents => one [pre.secured,0,1]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let filing := ev.history.2.getD 1 0
  let qty := ev.history.2.getD 2 0
  let correct := ev.history.2.getD 3 0
  let pre := min 1400 (2100-paid)
  let q := correct*min pre qty
  one [pre,q*bit (filing<6),bit (q>0 && filing==6)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  match sheet with
  | [remaining,survives,unknown] =>
    survives≤remaining && remaining+paid≤2100 && (unknown==0 || (remaining>0 && survives==0))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1400,1400,0]],[[1400,0,0]],[[1400,0,1]],[[1400,0,0]],[[900,900,0]],[[900,500,0]],[[0,0,0]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P113

namespace P114
/- 3.12/2 · 161:5 · Obligations.Audit.BookDischarge.fallback
Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Увеличение капитала при сохранении даты
Сарбаш. Прежние условия поручительства сохраняются при несогласованном ухудшении. Оценка по дате получения согласия — реконструкция.
До дня 4 сумма 100. Изменение действует с 4. Нет предварительного согласия и дробления. Отдельное волеизъявление может охватить прежнюю дату. Нулевая ставка.
Поля фактов · revised:новый капитал;receipt:получено согласие;fromDay:охват с;cut:состояние на;seen:знаем по
Поля ведомости · debtor:Д должен;surety:предел П;gap:без обеспечения
Д должен 150, П отвечает за 100 до появления применимого согласия. Снижение капитала само по себе не ухудшает положение.
Расчёт без частичного согласия. Согласие без прежнего охвата нельзя переносить назад. -/
def docketKey : String := "Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Увеличение капитала при сохранении даты"

def inputs : List Input :=
  [hearing docketKey [150,7,4] 5 6 0,
   hearing docketKey [150,7,4] 5 7 0,
   hearing docketKey [150,7,6] 5 7 0,
   hearing docketKey [150,7,4] 3 6 0,
   hearing docketKey [80,7,4] 5 6 0,
   hearing docketKey [100,7,4] 5 6 0,
   hearing docketKey [150,6,4] 5 6 0,
   hearing docketKey [150,8,4] 5 7 0,
   hearing docketKey [150,5,4] 5 6 0]

def actual (ev : Input) : Outcomes :=
  let revised := ev.history.2.getD 0 0
  let receipt := ev.history.2.getD 1 0
  let fromDay := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let old : Conditions := ⟨100,0,.fixed BookDischarge.feb⟩
  let a : Amendment := {effectiveOn := 4, revised := {old with principal := revised}, specific := some ⟨receipt,fromDay⟩}
  let r := Change.reading old (some a) cut seen
  one [r.debtor.principal,r.surety.principal,r.debtor.principal-r.surety.principal]

def separate (ev : Input) : Outcomes :=
  let revised := ev.history.2.getD 0 0
  let receipt := ev.history.2.getD 1 0
  let fromDay := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let x := if cut<4 then 100 else revised
  let y := if receipt>seen || fromDay>cut then min 100 x else x
  one [x,y,x-y]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [debtor,surety,gap] =>
    debtor==gap+surety && (cut≥4 || debtor==100)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[150,100,50]],[[150,150,0]],[[150,100,50]],[[100,100,0]],[[80,80,0]],[[100,100,0]],[[150,150,0]],[[150,100,50]],[[150,150,0]]] := by
  rw [trial.replay checked]
  rfl
end P114

namespace P115
/- 3.12/3 · 163:20 · Obligations.Audit.BookDischarge.ended_iff
Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Согласие П на перевод долга 1 лицу 2
Сарбаш. Согласие на конкретного нового должника в пределах разумного срока.
Перевод в день 3, сообщение в 4, крайний день 6 установлен. Заблаговременного согласия нет. День знания 8.
Поля фактов · person:за кого согласие;answer:день согласия;notice:извещение;cut:день
Поля ведомости · party:должник;state:0 конец 1 действует 2 ожидаем;collect:можно требовать 70
Согласие о 2 к шестому дню сохраняет обеспечение. Позднее или данное за 3 исключает его по истечении срока. Без сообщения отсчёт не запускается.
В ожидании доступная сумма отмечена нулём и отдельным статусом 2. Вопрос о фактической разумности срока оставлен за входом. -/
def docketKey : String := "Проверяются отдельные изменения отношения. Суммы и пределы выражены в целых единицах · Согласие П на перевод долга 1 лицу 2"

def inputs : List Input :=
  [hearing docketKey [2,6,1] 7 8 0,
   hearing docketKey [2,7,1] 7 8 0,
   hearing docketKey [2,7,1] 6 8 0,
   hearing docketKey [3,6,1] 7 8 0,
   hearing docketKey [2,6,1] 2 8 0,
   hearing docketKey [2,7,0] 7 8 0,
   hearing docketKey [3,6,0] 7 8 0]

def actual (ev : Input) : Outcomes :=
  let person := ev.history.2.getD 0 0
  let answer := ev.history.2.getD 1 0
  let notice := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let raw := BookDischarge.transfer answer
  let t := {raw with expressConsent := some (person,answer), notice := if on notice then raw.notice else none}
  let r := (Succession.debtTransfer t).atDay 1 cut
  one [r.debtor,standingCode r.standing,if r.standing == .continues then 70 else 0]

def separate (ev : Input) : Outcomes :=
  let person := ev.history.2.getD 0 0
  let answer := ev.history.2.getD 1 0
  let notice := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let before := cut<3
  let continues := before || (person==2 && answer≤cut && (notice==0 || answer≤6))
  one [if before then 1 else 2,if continues then 1 else if notice==1 && cut>6 then 0 else 2,70*bit continues]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [party,state,collect] =>
    collect==70*bit (state==1) && party==1+bit (cut≥3)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,1,70]],[[2,0,0]],[[2,2,0]],[[2,0,0]],[[1,1,70]],[[2,1,70]],[[2,2,0]]] := by
  rw [trial.replay checked]
  rfl
end P115

end Obligations.Audit.Trial272.Discharge
