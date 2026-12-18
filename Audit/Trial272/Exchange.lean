import Audit.Trial272.Kernel
import Audit.BookSynallagmaProtection
import Audit.BookSynallagmaSuits
import Audit.BookSynallagmaTests
import Audit.BookTriggerExercise
import Audit.BookTriggerTests

namespace Obligations.Audit.Trial272.Exchange
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ReciprocalPerformance
def supply : Exchange Nat Nat := BookSynallagma.sale
def journal (goods price : Nat) : Journal := [⟨.provider,1,goods⟩,⟨.customer,1,price⟩]
def rules := BookSynallagma.rules
def recover (t : Terms) (j : Journal) (k day : Nat) (d : Option Declaration := none) : Record :=
  match suit supply t j .provider k day d with
  | .ok (.passes328 o) => [1,o.creditor,o.debtor,k]
  | .ok .outsideBalance => [2,0,0,0]
  | .ok .ownPerformanceMissing => [3,0,0,0]
  | .ok (.limitedByDeclaration _ left) => [4,0,0,left]
  | _ => []

namespace P078
/- 2.25/§ · 111:20 · Obligations.Audit.BookTrigger.exercise_iff
Отказ от аренды при отсутствии оговорённого события к дню 15
Сарбаш об обусловленном осуществлении права. Хронология с поздним доказательством — реконструкция.
Участники 0 и 1 предприниматели. Ожидание после получения заявления 2 дня. Событие при наличии произошло в день 13. При его отсутствии запись подтверждает отсутствие по 15-й день, если поступила к срезу. Нулевое вручение означает недоставку.
Поля фактов · received:получено;occurs:событие;proof:есть запись об отсутствии к срезу;cut:дата
Поля ведомости · openQ:не хватает данных;effective:эффект есть;day:день эффекта
В день 15 заявление уже допустимо. Вручённое в день 14 не приобретает силы от ожидания. Без записи об отсутствии право остаётся неопределённым.
Без записи при отсутствии наблюдаемого события никакой отказ по существу не выводится. -/
def docketKey : String := "Отказ от аренды при отсутствии оговорённого события к дню 15"

def inputs : List Input :=
  [hearing docketKey [21,0,1] 23 25 0,
   hearing docketKey [21,0,1] 22 25 0,
   hearing docketKey [21,0,0] 23 25 0,
   hearing docketKey [21,1,0] 23 25 0,
   hearing docketKey [14,0,1] 23 25 0,
   hearing docketKey [15,0,1] 23 25 0,
   hearing docketKey [0,0,1] 23 25 0]

def actual (ev : Input) : Outcomes :=
  let received := ev.history.2.getD 0 0
  let occurs := ev.history.2.getD 1 0
  let proof := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let ns : List PerformanceTerm.Trigger := if on occurs then [⟨some 13,none⟩] else []
  let fs : List ConditionalPerformance.AbsenceFinding := if on proof then [⟨20,15,by decide⟩] else []
  let n : UnilateralExercise.Notice BookTrigger.lease := ⟨(),if on received then .received received else .undelivered,true,false⟩
  let c := BookTrigger.clause ns fs 15 cut
  match ConditionalPerformance.exerciseDay c BookTrigger.lease n cut with
  | .ok d => one [0,bit d.isSome,d.getD 0]
  | .error .evidenceMissing => one [1,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let received := ev.history.2.getD 0 0
  let occurs := ev.history.2.getD 1 0
  let proof := ev.history.2.getD 2 0
  let cut := ev.cut.day
  if occurs==1 then one [0,0,0] else if proof==0 then one [1,0,0]
  else if received < 15 || received+2 > cut then one [0,0,0] else one [0,1,received+2]

def balance (ev : Input) (sheet : Record) : Bool :=
  let received := ev.history.2.getD 0 0
  let cut := ev.cut.day
  match sheet with
  | [openQ,effective,day] =>
    openQ+effective ≤ 1 && day==effective*(received+2) && day ≤ cut
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,23]],[[0,0,0]],[[1,0,0]],[[0,0,0]],[[0,0,0]],[[0,1,17]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P078

namespace P079
/- 2.26/1 · 114:24 · Obligations.Audit.BookSynallagma.prepayment
Вправе ли продавец взыскать все 40 без поставки
Сарбаш о предоплате. Особая возможность иска без своего исполнения выделена для сравнения.
Продажа 7. Продавец 0, покупатель 1. Четыре штуки по 10, срок обеих сторон в день 1. Указанные исполнения в этот день. Других уплат нет. При отсутствии специального условия требуется покрыть цену встречной передачей.
Поля фактов · qty:передано;special:особое основание иска
Поля ведомости · ok:иск проходит 328;amount:охвачено иском;missing:не поставлено
Поставка трёх единиц не даёт основания для всех 40. Одна четвёртая вещь замыкает встречность. Специальное разрешение изменяет предел.
Это проверка препятствия к иску по встречности. Остальные основания судебной защиты предполагаются отдельно. -/
def docketKey : String := "Вправе ли продавец взыскать все 40 без поставки"

def inputs : List Input :=
  [hearing docketKey [4,0] 2 2 0,
   hearing docketKey [0,0] 2 2 0,
   hearing docketKey [3,0] 2 2 0,
   hearing docketKey [0,1] 2 2 0,
   hearing docketKey [3,1] 2 2 0]

def actual (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let special := ev.history.2.getD 1 0
  let t := {rules .proportional with courtWithoutOwnPerformance := fun _ => on special}
  let j := journal qty 0
  let ok := ((recover t j 40 ev.cut.day).head? == some 1)
  one [bit ok,40*bit ok,remaining supply j .provider ev.cut.day]

def separate (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let special := ev.history.2.getD 1 0
  one [max special (bit (qty==4)),if special+qty/4>0 then 40 else 0,4-qty]

def balance (ev : Input) (sheet : Record) : Bool :=
  let qty := ev.history.2.getD 0 0
  let special := ev.history.2.getD 1 0
  match sheet with
  | [ok,amount,missing] =>
    amount==40*ok && missing+qty==4 && (special==1 || ok*missing==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,40,0]],[[0,0,4]],[[0,0,1]],[[1,40,4]],[[1,40,1]]] := by
  rw [trial.replay checked]
  rfl
end P079

namespace P080
/- 2.26/2 · 115:13 · Obligations.Audit.BookSynallagma.partition
Какая часть цены защищена при недопоставке
Сарбаш, взаимность и пропорциональное приостановление.
Продажа 7. Продавец 0, покупатель 1. Четыре штуки по 10, срок обеих сторон в день 1. Указанные исполнения в этот день. На день 2 нет иных препятствий. Покупатель рассматривает приостановление, не отказ.
Поля фактов · qty:поставка;paid:уплата
Поля ведомости · rest:не оплачено;shield:защита;exposed:вне защиты;missing:стоимость недостающего
При двух вещах и 10 оплаты защищены 20 из 30. Если уже уплачено 25, приостановить можно только 15. Полная поставка исключает защиту.
Просрочка установлена. Делимость цены и однородность партии существенны. -/
def docketKey : String := "Какая часть цены защищена при недопоставке"

def inputs : List Input :=
  [hearing docketKey [2,10] 2 2 0,
   hearing docketKey [3,10] 2 2 0,
   hearing docketKey [2,25] 2 2 0,
   hearing docketKey [4,10] 2 2 0,
   hearing docketKey [2,40] 2 2 0,
   hearing docketKey [0,10] 2 2 0]

def actual (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let j := journal qty paid
  match protection supply (rules .proportional) j .customer .suspend none ev.cut.day with
  | .ok p => one [remaining supply j .customer ev.cut.day,p.qty,BookSynallagma.delivered supply j ev.cut.day-BookSynallagma.paid supply j ev.cut.day,BookSynallagma.uncovered supply j ev.cut.day]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let v := qty*10
  one [40-paid,40-max v paid,v-paid,40-v]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 1 0
  match sheet with
  | [rest,shield,exposed,missing] =>
    rest==shield+exposed && rest+paid==40 && shield ≤ missing
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[30,20,10,20]],[[30,10,20,10]],[[15,15,0,20]],[[30,0,30,0]],[[0,0,0,20]],[[30,30,0,40]]] := by
  rw [trial.replay checked]
  rfl
end P080

namespace P081
/- 2.26/3 · 117:13 · Obligations.Audit.BookSynallagma.suit_iff
Какую часть остатка цены можно потребовать при заявлении покупателя
Сарбаш о пределах встречного иска. Исходы для делимой партии в проекте.
Продажа 7. Продавец 0, покупатель 1. Четыре штуки по 10, срок обеих сторон в день 1. Указанные исполнения в этот день. В день 2 при наличии покупатель заявил приостановление 10. На опыт отобраны только случаи, где заявление укладывается в недопоставку. Код 1 проходит, 2 вне остатка, 3 не хватает встречного, 4 ограничено заявлением.
Поля фактов · goods:вещей;paid:оплачено;k:иск;decl:вручение
Поля ведомости · state:код;creditor:истец при успехе;debtor:ответчик;amount:успех или предел заявления
При поставке на 20 и получении 10 проходит иск на 10. Следующая единица выходит за вклад. При требовании 21 заявление ограничивает предел раньше оценки встречности.
Отдельная несовместимость исполнившейся поставки с сохранением полного отказа проверена в noConsistentRefusal. -/
def docketKey : String := "Какую часть остатка цены можно потребовать при заявлении покупателя"

def inputs : List Input :=
  [hearing docketKey [2,10,10,1] 2 2 0,
   hearing docketKey [2,10,11,1] 2 2 0,
   hearing docketKey [2,10,21,1] 2 2 0,
   hearing docketKey [2,10,21,0] 2 2 0,
   hearing docketKey [2,10,31,1] 2 2 0,
   hearing docketKey [3,10,11,1] 2 2 0,
   hearing docketKey [2,11,10,1] 2 2 0,
   hearing docketKey [2,10,0,1] 2 2 0]

def actual (ev : Input) : Outcomes :=
  let goods := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let k := ev.history.2.getD 2 0
  let decl := ev.history.2.getD 3 0
  let d := Declaration.mk .suspend (.received 2) 10 none
  one (recover (rules .proportional) (journal goods paid) k ev.cut.day (if on decl then some d else none))

def separate (ev : Input) : Outcomes :=
  let goods := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let k := ev.history.2.getD 2 0
  let decl := ev.history.2.getD 3 0
  if k == 0 || k+paid>40 then one [2,0,0,0] else if k+paid+10*decl>40 then one [4,0,0,40-paid-10*decl]
  else if k+paid>10*goods then one [3,0,0,0] else one [1,0,1,k]

def balance (ev : Input) (sheet : Record) : Bool :=
  let goods := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  match sheet with
  | [state,creditor,debtor,amount] =>
    creditor==0 && (state != 1 || (debtor==1 && amount+paid ≤ goods*10)) && amount+paid ≤ 40
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,1,10]],[[3,0,0,0]],[[4,0,0,20]],[[3,0,0,0]],[[2,0,0,0]],[[1,0,1,11]],[[3,0,0,0]],[[2,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem noConsistentRefusal :
    ¬ BookSynallagma.checked BookSynallagma.sale (rules .proportional)
      BookSynallagma.cured 3 BookSynallagma.refusedHalf 20 :=
  BookSynallagma.contradictory_receipt.2.1
end P081

namespace P082
/- 2.26/4 · 118:32 · Obligations.Audit.BookSynallagma.scope_test
Можно ли остановить всю оплату до поставки последней вещи
Сарбаш, договорное определение пределов. Расчёт с проверкой последующего устранения нарушения.
Продажа 7. Продавец 0, покупатель 1. Четыре штуки по 10, срок обеих сторон в день 1. Указанные исполнения в этот день. Политика 0 пропорция, 1 до полного, 2 предел 5, 3 исключено. Если недопоставка исправлена, остальное передано в день 3.
Поля фактов · policy:предел;goods:передано в день 1;cure:восполнено;cut:срез
Поля ведомости · held:можно приостановить;freeAmt:за пределом защиты;left:вещей не хватает
Те же две недостающие вещи при четырёх политиках дают 20, 40, 5 или 0 защиты. Преждевременный запрос и восполнение недопоставки исключают текущее приостановление.
Это доступный объём, не совершённое распоряжение. Предвидимая будущая угроза отсутствует. -/
def docketKey : String := "Можно ли остановить всю оплату до поставки последней вещи"

def inputs : List Input :=
  [hearing docketKey [1,2,0] 2 3 0,
   hearing docketKey [0,2,0] 2 3 0,
   hearing docketKey [2,2,0] 2 3 0,
   hearing docketKey [3,2,0] 2 3 0,
   hearing docketKey [1,4,0] 2 3 0,
   hearing docketKey [1,2,1] 2 3 0,
   hearing docketKey [1,2,1] 3 3 0,
   hearing docketKey [1,2,0] 1 3 0,
   hearing docketKey [1,2,0] 3 3 0]

def actual (ev : Input) : Outcomes :=
  let policy := ev.history.2.getD 0 0
  let goods := ev.history.2.getD 1 0
  let cure := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let scope : Scope := match policy with | 1 => .untilFull | 2 => .restricted 5 | 3 => .excluded | _ => .proportional
  let j := journal goods 0 ++ (if on cure then [⟨.provider,3,4-goods⟩] else [])
  match protection supply (rules scope) j .customer .suspend none cut with
  | .ok v => one [v.qty,40-v.qty,remaining supply j .provider cut]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let policy := ev.history.2.getD 0 0
  let goods := ev.history.2.getD 1 0
  let cure := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let n := if cure==1 && cut≥3 then 0 else 4-goods
  let z := if cut ≤ 1 || n==0 || policy==3 then 0 else if policy==0 then 10*n else if policy==1 then 40 else 5
  one [z,40-z,n]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [held,freeAmt,left] =>
    held+freeAmt==40 && (left>0 || held==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[40,0,2]],[[20,20,2]],[[5,35,2]],[[0,40,2]],[[0,40,0]],[[40,0,2]],[[0,40,0]],[[0,40,2]],[[40,0,2]]] := by
  rw [trial.replay checked]
  rfl
end P082

end Obligations.Audit.Trial272.Exchange
