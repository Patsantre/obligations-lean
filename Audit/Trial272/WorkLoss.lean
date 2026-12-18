import Audit.Trial272.Kernel
import Audit.BookPointLossPrice
import Audit.FullDamagesConsistency
import Obligations.ContractTransferExamples
import Obligations.Damages

namespace Obligations.Audit.Trial272.WorkLoss
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages
def lossRef : Ref Nat Nat := ⟨1,2,3,4,5,atDay 4⟩
def proved := ClaimTransfer.Statutory.Evidence.decided true (atDay 5)
def lossBook (heads : List (Head Nat)) : File Nat Nat :=
  {ref := lossRef,market := {place := 1,currency := 9},completeThrough := atDay 20,heads}
def result (f : File Nat Nat) (u : Surety.Moment) :=
  f.award (some ⟨lossRef,.liable⟩) (atDay 6) u (fun _ n => n)

namespace P204
/- 5.1/1 · 250:40 · Obligations.Damages.noBreachNoSecondaryDuty
Первый спор продолжает передачу подряда. Далее отдельная денежная оценка по договору 1, долгу 2, эпизоду 3 дня 4, должник 4, кредитор 5, валюта 9. Последний спор о запрете действия самостоятелен. · Просрочка новой стороны подряда и вторичная обязанность
Сарбаш о нарушении. Время просрочки из предметного модуля подряда.
По делу 4.16/§ весь договор перешёл 10. Из 10 секций исполнены 4 и ещё 2. Срок 20. Если есть просрочка, к ней относятся доказанные расходы 40, освобождения нет.
Поля фактов · finish:завершение четырёх секций;cut:срез
Поля ведомости · leftN:секций осталось;damagesN:убытки;dutyN:новый обязан заплатить заказчику;delayN:была просрочка
При завершении в день 21 основное исполнение уже закрыто, но пропуск дня 20 порождает требование 40. Завершение 20 его исключает.
Дата расхода и его условная принадлежность эпизоду установлены. Вопрос об ответственности за иной день не решался. -/
def docketKey : String := "Первый спор продолжает передачу подряда. Далее отдельная денежная оценка по договору 1, долгу 2, эпизоду 3 дня 4, должник 4, кредитор 5, валюта 9. Последний спор о запрете действия самостоятелен. · Просрочка новой стороны подряда и вторичная обязанность"

def inputs : List Input :=
  [hearing docketKey [21] 21 30 0,
   hearing docketKey [20] 21 30 0,
   hearing docketKey [19] 21 30 0,
   hearing docketKey [21] 20 30 0,
   hearing docketKey [22] 21 30 0,
   hearing docketKey [22] 22 30 0,
   hearing docketKey [20] 20 30 0]

def actual (ev : Input) : Outcomes :=
  let finish := ev.history.2.getD 0 0
  let cut := ev.cut.day
  let c := ContractTransferExamples.construction
  let row := ClaimTransfer.Entry.mk "работы" "З" ⟨finish,12⟩ (DebtAssumption.Posting.external (Key := String) ⟨"новый подрядчик","заказчик","секция",4,.principal⟩)
  let doc := {c with performance := c.performance ++ [row]}
  let stamp := atDay 21
  let r := Ref.mk c.source.contract "работы" "срыв" "новый подрядчик" "заказчик" stamp
  let f : File String String := {ref := r,market := {place := "А",currency := "рубль"},completeThrough := atDay 30,heads := [⟨"расход",stamp,.decided true (atDay 23),.actual (.established 40 (atDay 23))⟩]}
  let now : Surety.Moment := ⟨cut,18⟩
  match doc.statement now ev.knownThrough,workDelay doc "работы" "срыв" now ev.knownThrough (fun _ => .liable) with
  | .ok s,.ok event =>
    match f.award event now ev.knownThrough (fun _ n => n),s.duties.head? with
    | .ok z,some p => one [p.remaining,z.damages,bit (z.damagesDuty.any fun x => x.debtor==r.debtor && x.creditor==r.creditor),bit event.isSome]
    | _,_ => []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let finish := ev.history.2.getD 0 0
  let cut := ev.cut.day
  let d := bit (finish>20 && cut>20)
  one [4*bit (finish>cut),40*d,d,d]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [leftN,damagesN,dutyN,delayN] =>
    damagesN==40*dutyN && dutyN==delayN && leftN≤4
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,40,1,1]],[[0,0,0,0]],[[0,0,0,0]],[[4,0,0,0]],[[4,40,1,1]],[[0,40,1,1]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P204

namespace P205
/- 5.1/2 · 253:12 · Obligations.Audit.FullDamagesConsistency.full_award
Первый спор продолжает передачу подряда. Далее отдельная денежная оценка по договору 1, долгу 2, эпизоду 3 дня 4, должник 4, кредитор 5, валюта 9. Последний спор о запрете действия самостоятелен. · Итог полного возмещения
Сарбаш о полном возмещении. Нижняя граница упущенной выгоды и зачёт поступлений по модели.
Реальный ущерб 60, торговля 100 с издержками 70 вместо нулевого факта. Доход нарушителя сопоставим. Отдельно восстановление по статье 7 и уплата возмещения.
Поля фактов · gainN:доход нарушителя;repaired:восстановление;paidN:платёж;headN:статья восстановления
Поля ведомости · actualN:ущерб;profitN:упущенная выгода;creditN:зачтено восстановления;due:остаток;dutyN:1 обязанность 4 перед 5 2 ошибка адресации возмещения
При доходе 40 и потере 30 учитывается 40 один раз. Восстановление сверх 60 не поглощает выгоду.
При сумме возмещения сверх потери вторичная обязанность нулевая. При восстановлении статьи выгоды вместо ущерба вход отвергнут, флаг 2. Встречный возврат не определяется. -/
def docketKey : String := "Первый спор продолжает передачу подряда. Далее отдельная денежная оценка по договору 1, долгу 2, эпизоду 3 дня 4, должник 4, кредитор 5, валюта 9. Последний спор о запрете действия самостоятелен. · Итог полного возмещения"

def inputs : List Input :=
  [hearing docketKey [40,20,15,7] 6 6 0,
   hearing docketKey [20,20,15,7] 6 6 0,
   hearing docketKey [30,20,15,7] 6 6 0,
   hearing docketKey [40,70,15,7] 6 6 0,
   hearing docketKey [40,20,80,7] 6 6 0,
   hearing docketKey [40,20,15,8] 6 6 0,
   hearing docketKey [40,20,16,7] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let gainN := ev.history.2.getD 0 0
  let repaired := ev.history.2.getD 1 0
  let paidN := ev.history.2.getD 2 0
  let headN := ev.history.2.getD 3 0
  let f := lossBook [⟨7,atDay 4,proved,.actual (.established 60 (atDay 5))⟩,⟨8,atDay 4,proved,.profit proved ⟨100,70,0,0⟩⟩]
  let doc := {f with infringerIncome := some ⟨atDay 4,proved,.established gainN (atDay 5)⟩,receipts := [⟨f.ref,10,9,atDay 5,atDay 5,.restored headN,repaired⟩,⟨f.ref,11,9,atDay 6,atDay 6,.paidDamages,paidN⟩]}
  match result doc ev.knownThrough with
  | .ok z => one [z.actual,z.profit,z.restored,z.damages,bit (z.damagesDuty.any fun d => d.debtor==4 && d.creditor==5)]
  | .error .scope => one [0,0,0,0,2]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let gainN := ev.history.2.getD 0 0
  let repaired := ev.history.2.getD 1 0
  let paidN := ev.history.2.getD 2 0
  let headN := ev.history.2.getD 3 0
  if headN != 7 then one [0,0,0,0,2] else
  let x := max 30 gainN
  let c := if headN==7 then min 60 repaired else 0
  let net := 60+x-(c+paidN)
  one [60,x,c,net,bit (net>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let gainN := ev.history.2.getD 0 0
  let paidN := ev.history.2.getD 2 0
  let headN := ev.history.2.getD 3 0
  match sheet with
  | [actualN,profitN,creditN,due,dutyN] =>
    due+min (actualN+profitN) (creditN+paidN)==actualN+profitN && (due>0)==(dutyN==1) && creditN≤actualN && ((dutyN==2 && headN != 7) || gainN≤profitN)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[60,40,20,65,1]],[[60,30,20,55,1]],[[60,30,20,55,1]],[[60,40,60,25,1]],[[60,40,20,0,0]],[[0,0,0,0,2]],[[60,40,20,64,1]]] := by
  rw [trial.replay checked]
  rfl
end P205

namespace P206
/- 5.1/3 · 255:3 · Obligations.Audit.BookPointLoss.price
Первый спор продолжает передачу подряда. Далее отдельная денежная оценка по договору 1, долгу 2, эпизоду 3 дня 4, должник 4, кредитор 5, валюта 9. Последний спор о запрете действия самостоятелен. · Цена замещения по особому сроку
Сарбаш о дате оценки. Специальный день задан соглашением.
Две единицы товара 11. Иск подан 6 в месте 1, альтернативная оговорка о дне 8. Котировки 10, 12 и 15 в разных местах и датах.
Поля фактов · special:особый срок;town:место особой оценки;seen:известно по
Поля ведомости · status:1 посчитано 2 дата не наступила 3 нет котировки;placeN:рынок;dateN:день;due:возмещение
Ровно 8 применяется рынок 2 и сумма 30. До этой даты нет основания брать вместо неё цену иска. Чужая валюта не закрывает пробел.
Это модель оценки убытка, отдельная от конкретной замещающей сделки. -/
def docketKey : String := "Первый спор продолжает передачу подряда. Далее отдельная денежная оценка по договору 1, долгу 2, эпизоду 3 дня 4, должник 4, кредитор 5, валюта 9. Последний спор о запрете действия самостоятелен. · Цена замещения по особому сроку"

def inputs : List Input :=
  [hearing docketKey [1,2] 6 8 0,
   hearing docketKey [1,2] 6 7 0,
   hearing docketKey [0,2] 6 7 0,
   hearing docketKey [1,1] 6 8 0,
   hearing docketKey [1,3] 6 8 0,
   hearing docketKey [1,2] 6 9 0,
   hearing docketKey [0,2] 6 8 0]

def actual (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let town := ev.history.2.getD 1 0
  let f := lossBook [⟨7,atDay 4,proved,.actual (.localPrice 11 2)⟩]
  let m : Market Nat := {place := 1,currency := 9,filed := some (atDay 6),special := if on special then some (.agreement,town,8) else none,quotes := [⟨11,1,9,6,10,atDay 6⟩,⟨11,1,9,8,12,atDay 8⟩,⟨11,2,9,8,15,atDay 8⟩,⟨11,3,1,8,50,atDay 8⟩]}
  match m.basis ev.knownThrough,result {f with market := m} ev.knownThrough with
  | .ok (p,d),.ok z => one [1,p,d,z.damages]
  | .error .priceDate,.error .priceDate => one [2,0,0,0]
  | .ok (p,d),.error (.marketEvidence 11) => one [3,p,d,0]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let town := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  if special==0 then one [1,1,6,2*10] else if seen<8 then one [2,0,0,0] else
  if town==3 then one [3,3,8,0] else one [1,town,8,2*(if town==1 then 12 else 15)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let seen := ev.knownThrough.day
  match sheet with
  | [status,placeN,dateN,due] =>
    dateN≤seen && (due>0)==(status==1) && (placeN==0)==(status==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,2,8,30]],[[2,0,0,0]],[[1,1,6,20]],[[1,1,8,24]],[[3,3,8,0]],[[1,2,8,30]],[[1,1,6,20]]] := by
  rw [trial.replay checked]
  rfl
end P206

end Obligations.Audit.Trial272.WorkLoss
