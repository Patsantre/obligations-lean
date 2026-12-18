import Audit.Trial272.Kernel
import Audit.BookBarrierTests
import Audit.BookPointLossFault
import Audit.MutualDelayConsistency
import Obligations.DelayRemedies

namespace Obligations.Audit.Trial272.Hindrance
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Delay Damages
def yes := ClaimTransfer.Statutory.Evidence.decided true (atDay 1)
def no := ClaimTransfer.Statutory.Evidence.decided false (atDay 1)
def obligation : Ref Nat Nat := ⟨0,1,2,3,4,atDay 1⟩
def history (n a b : Nat) : Delay.Case Nat Nat :=
  let barrier : Barrier Nat Nat := {ref := obligation,id := 5,actor := 4,receivesAs := .creditor,part := ⟨0,n⟩,starts := atDay a,established := yes,ends := some (atDay b,.decided true (atDay b)),ground := .refusedTender yes yes,otherwiseAble := yes,preventsPerformance := yes}
  {schedule := ⟨obligation,atDay 0,2,[⟨atDay 1,2⟩],[],atDay 12⟩,barriers := [barrier]}
def bill (r : Ref Nat Nat) : Damages.File Nat Nat :=
  {ref := r,market := {place := 20,currency := 9},completeThrough := atDay 12,heads := [⟨7,atDay 8,.decided true (atDay 8),.actual (.established 40 (atDay 8))⟩]}
def refusal (c : Delay.Case Nat Nat) (part : Subsidiary.Portion) (start notice sender : Nat) :=
  let n : PerformanceAfterLiability.Refusal Nat Nat := ⟨⟨0,1⟩,sender,3,atDay notice,.decided true (atDay notice),.decided true (atDay notice)⟩
  match c.refusal part (atDay start) n (atDay 8) (atDay 10),c.withRefusal 11 part (atDay start) n (atDay 8) (atDay 10) with
  | .ok ok,.ok z =>
    match z.position z.whole (atDay 8) (atDay 10) with
    | .ok v => one [bit ok,v.outstanding,z.ends.length]
    | _ => []
  | _,_ => []

namespace P240
/- 5.14/1 · 295:21 · Obligations.Delay.no_delay_ground
Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Основание для конкретной статьи убытков за задержку
Сарбаш о просрочке должника. Тест требует всей указанной части для этой потери.
Препятствие с 1 до 3. Ущерб 40 к 8. Вменимость, причинная связь со статьёй и объективная просрочка различены.
Поля фактов · blocked:единиц перекрыто;whenN:день задержки;startN:0 всё 1 вторая часть;caused:связь
Поля ведомости · late:просрочено из проверяемого;groundN:просрочка этой части;due:убытки
Просрочки второй единицы недостаточно для убытка, предполагающего задержку обеих. При отсутствии причинной связи просрочка остаётся, сумма исключается.
Частичное покрытие этой неделимой статьи не постулируется. -/
def docketKey : String := "Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Основание для конкретной статьи убытков за задержку"

def inputs : List Input :=
  [hearing docketKey [1,2,1,1] 8 10 0,
   hearing docketKey [2,2,1,1] 8 10 0,
   hearing docketKey [1,2,0,1] 8 10 0,
   hearing docketKey [1,3,0,1] 8 10 0,
   hearing docketKey [1,2,1,0] 8 10 0,
   hearing docketKey [2,3,1,1] 8 10 0]

def actual (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let whenN := ev.history.2.getD 1 0
  let startN := ev.history.2.getD 2 0
  let caused := ev.history.2.getD 3 0
  let c := history blocked 1 3
  let part : Subsidiary.Portion := ⟨startN,2⟩
  let fault : Responsibility.Case Nat Nat := {ref := obligation,factsAt := fun _ => {wrongful := yes,inBusiness := no,care := ⟨no,no⟩}}
  let cause := Cause.delay (atDay whenN)
  let links : List (Link Nat) := [⟨.head 7,part,cause,if on caused then yes else no⟩]
  match c.position part (atDay whenN) ev.knownThrough,c.covers fault part cause ev.knownThrough,c.debtorAward fault (bill obligation) links ev.cut ev.knownThrough (fun _ n => n) with
  | .ok p,.ok (some q),.ok z => one [p.debtorDelay.certain,bit q,z.damages]
  | _,_,_ => []

def separate (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let whenN := ev.history.2.getD 1 0
  let startN := ev.history.2.getD 2 0
  let caused := ev.history.2.getD 3 0
  let lo := if whenN<3 then max blocked startN else startN
  one [2-lo,bit (lo==startN),40*caused*bit (lo==startN)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let startN := ev.history.2.getD 2 0
  let caused := ev.history.2.getD 3 0
  match sheet with
  | [late,groundN,due] =>
    late≤2-startN && (groundN==1)==(late+startN==2) && due==40*groundN*caused
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,40]],[[0,0,0]],[[1,0,0]],[[2,1,40]],[[1,1,0]],[[1,1,40]]] := by
  rw [trial.replay checked]
  rfl
end P240

namespace P241
/- 5.14/2 · 296:31 · Obligations.Audit.BookPointLoss.premature
Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Преждевременный отказ и непогашенный остаток
Сарбаш об утрате интереса. Дата источника просрочки и момент действия отказа сравниваются в модели.
Препятствие закрывает обе единицы до 3. Предполагаемая потеря интереса из-за задержки с 3. Отказ относится к последней единице до дня 8.
Поля фактов · served:отказ;sender:отправитель;delayN:источник просрочки
Поля ведомости · accepted:действует;debt:осталось;recordsN:событий прекращения
До подтверждённого момента отказ не прекращает обязательство. При совпадении моментов и правильном адресанте остаётся единица.
Потеря интереса оценивается по указанному эпизоду. Простое наступление срока не доказывает её. -/
def docketKey : String := "Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Преждевременный отказ и непогашенный остаток"

def inputs : List Input :=
  [hearing docketKey [3,4,3] 8 10 0,
   hearing docketKey [2,4,3] 8 10 0,
   hearing docketKey [4,4,3] 8 10 0,
   hearing docketKey [3,9,3] 8 10 0,
   hearing docketKey [3,4,4] 8 10 0,
   hearing docketKey [3,4,2] 8 10 0,
   hearing docketKey [9,4,3] 8 10 0]

def actual (ev : Input) : Outcomes :=
  let served := ev.history.2.getD 0 0
  let sender := ev.history.2.getD 1 0
  let delayN := ev.history.2.getD 2 0
  refusal (history 2 1 3) ⟨1,2⟩ delayN served sender

def separate (ev : Input) : Outcomes :=
  let served := ev.history.2.getD 0 0
  let sender := ev.history.2.getD 1 0
  let delayN := ev.history.2.getD 2 0
  let ok := bit (sender==4 && delayN≥3 && served≥delayN && served≤8)
  one [ok,2-ok,ok]

def balance (ev : Input) (sheet : Record) : Bool :=
  let served := ev.history.2.getD 0 0
  let delayN := ev.history.2.getD 2 0
  match sheet with
  | [accepted,debt,recordsN] =>
    accepted==recordsN && debt+accepted==2 && (accepted==0 || served≥delayN)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1]],[[0,2,0]],[[1,1,1]],[[0,2,0]],[[0,2,0]],[[0,2,0]],[[0,2,0]]] := by
  rw [trial.replay checked]
  rfl
end P241

namespace P242
/- 5.14/3 · 297:32 · Obligations.Audit.MutualDelayConsistency.period_balance
Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Отказ на разные части одного исполнения
Сарбаш о препятствии со стороны кредитора. В опыте оценивается каждая отгружаемая единица.
Отказ в связи с подтверждённой утратой интереса касается названного отрезка количества. Номер 0 первая единица, 1 вторая, 2 обе.
Поля фактов · blocked:не принято;unitN:часть;stamp:просрочка и отказ
Поля ведомости · accepted:отказ допустим;debt:осталось;recordsN:записей
Во второй день допустим отказ только от свободной второй единицы. На третьем дне возможно прекращение всего оставшегося исполнения.
Запись об отказе создаётся и применяется к остатку. Денежное возмещение в этом варианте не присуждается. -/
def docketKey : String := "Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Отказ на разные части одного исполнения"

def inputs : List Input :=
  [hearing docketKey [1,1,2] 8 10 0,
   hearing docketKey [2,1,2] 8 10 0,
   hearing docketKey [1,0,2] 8 10 0,
   hearing docketKey [1,2,2] 8 10 0,
   hearing docketKey [1,0,3] 8 10 0,
   hearing docketKey [1,2,3] 8 10 0,
   hearing docketKey [2,1,3] 8 10 0]

def actual (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let unitN := ev.history.2.getD 1 0
  let stamp := ev.history.2.getD 2 0
  let p : Subsidiary.Portion := if unitN==2 then ⟨0,2⟩ else ⟨unitN,unitN+1⟩
  refusal (history blocked 1 3) p stamp stamp 4

def separate (ev : Input) : Outcomes :=
  let blocked := ev.history.2.getD 0 0
  let unitN := ev.history.2.getD 1 0
  let stamp := ev.history.2.getD 2 0
  let ok := bit (stamp≥3 || (unitN==1 && blocked==1))
  one [ok,2-ok*(if unitN==2 then 2 else 1),ok]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [accepted,debt,recordsN] =>
    recordsN==accepted && debt≤2 && (debt<2)==(accepted==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1]],[[0,2,0]],[[0,2,0]],[[0,2,0]],[[1,1,1]],[[1,0,1]],[[1,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P242

namespace P243
/- 5.15/1 · 298:29 · Obligations.Audit.BookBarrier.exactInterval
Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Когда прерывается непрерывная просрочка
Сарбаш о препятствии. Для отдельных мгновений используется полуоткрытый интервал из модели.
Отдельное дело BookOverdue на единицу, кредитор 20, должник 10. Проверяется отсутствие перерыва от начала дня 7 до утраты вещи 12 и положение в контрольный момент.
Поля фактов · starts:начало;ends:конец;probe:проверяемый день
Поля ведомости · activeN:препятствие действует;continuous:просрочка от 7 до 12 непрерывна;late:единиц в просрочке
Препятствие, начавшееся в момент утраты, не прерывает предшествующую просрочку. Равным образом не прерывает её закончившееся ровно в 7.
Срез 12, включая проверку положения непосредственно перед утратой. Юридическое основание самой утраты отдельно не исследовано. -/
def docketKey : String := "Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Когда прерывается непрерывная просрочка"

def inputs : List Input :=
  [hearing docketKey [8,10,8] 12 20 0,
   hearing docketKey [8,10,7] 12 20 0,
   hearing docketKey [8,10,10] 12 20 0,
   hearing docketKey [8,10,9] 12 20 0,
   hearing docketKey [8,13,8] 12 20 0,
   hearing docketKey [12,13,8] 12 20 0,
   hearing docketKey [12,13,12] 12 20 0,
   hearing docketKey [6,10,8] 12 20 0,
   hearing docketKey [6,7,8] 12 20 0]

def actual (ev : Input) : Outcomes :=
  let starts := ev.history.2.getD 0 0
  let ends := ev.history.2.getD 1 0
  let probe := ev.history.2.getD 2 0
  let c := BookOverdue.history starts ends
  match BookBarrier.active starts ends probe,BookOverdue.late starts ends,c.position ⟨0,1⟩ (atDay probe) (atDay 20) with
  | some u,.ok (some v),.ok p => one [bit u,bit v,p.debtorDelay.certain]
  | _,_,_ => []

def separate (ev : Input) : Outcomes :=
  let starts := ev.history.2.getD 0 0
  let ends := ev.history.2.getD 1 0
  let probe := ev.history.2.getD 2 0
  let a := bit (starts≤probe && probe<ends)
  one [a,bit (starts≥12 || ends≤7),1-a]

def balance (ev : Input) (sheet : Record) : Bool :=
  let starts := ev.history.2.getD 0 0
  let ends := ev.history.2.getD 1 0
  match sheet with
  | [activeN,continuous,late] =>
    late+activeN==1 && (continuous==0 || ends≤7 || starts≥12)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0]],[[0,0,1]],[[0,0,1]],[[1,0,0]],[[1,0,0]],[[0,1,1]],[[1,1,0]],[[1,0,0]],[[0,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P243

namespace P244
/- 5.15/2 · 300:15 · Obligations.Audit.BookPointLoss.wrongSide
Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Кому предъявить обратное требование о расходах
Сарбаш о просрочке кредитора. Отдельно контролируется адресат в исходном файле убытков.
Препятствие 5 на первую единицу с 2 до 4. У должника 3 расход 40. Ключ обратного эпизода 8. Наличие освобождающих обстоятельств проверяется для кредитора.
Поля фактов · who:к кому;defence:освобождение;began:дата расходов по основанию
Поля ведомости · wrong:неверная сторона;due:платёж кредитора;toN:получатель;debt:исходный долг
Обратный платёж 40 причитается лицу 3, только если ответчик 4 и нет освобождения. Основной долг 2 остаётся.
Строки с другим ответчиком отвергаются по предмету. Отказ в сумме из-за освобождения кредитора отличается от этой ошибки. -/
def docketKey : String := "Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Кому предъявить обратное требование о расходах"

def inputs : List Input :=
  [hearing docketKey [4,0,2] 8 10 0,
   hearing docketKey [3,0,2] 8 10 0,
   hearing docketKey [7,0,2] 8 10 0,
   hearing docketKey [4,1,2] 8 10 0,
   hearing docketKey [4,0,4] 8 10 0,
   hearing docketKey [4,0,3] 8 10 0]

def actual (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let defence := ev.history.2.getD 1 0
  let began := ev.history.2.getD 2 0
  let c := history 1 2 4
  let why : Excuse Nat := ⟨if on defence then yes else no,fun _ => no,none⟩
  let f := bill ⟨0,1,8,who,3,atDay began⟩
  let p := c.position c.whole ev.cut ev.knownThrough
  let out := c.creditorAward 8 [5] ⟨0,1⟩ (atDay began) ev.cut ev.knownThrough why f (fun _ n => n)
  match p,out with
  | .ok z,.error .scope => one [1,0,0,z.outstanding]
  | .ok z,.ok a => one [0,a.damages,(a.damagesDuty.map (fun d => d.creditor)).getD 0,z.outstanding]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let defence := ev.history.2.getD 1 0
  let began := ev.history.2.getD 2 0
  let v := bit (who==4 && defence==0 && began≥2 && began<4)
  one [bit (who != 4),40*v,3*v,2]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [wrong,due,toN,debt] =>
    debt==2 && (due>0)==(toN==3) && (wrong==0 || due==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,40,3,2]],[[1,0,0,2]],[[1,0,0,2]],[[0,0,0,2]],[[0,0,0,2]],[[0,40,3,2]]] := by
  rw [trial.replay checked]
  rfl
end P244

namespace P245
/- 5.15/3 · 301:31 · Obligations.Audit.MutualDelayConsistency.period_balance
Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Перекрытие препятствий в денежном расчёте
Сарбаш о процентах при просрочке кредитора. Учебная единица начисления за единицу базы в каждый день.
Две единицы с оплатой за время пользования в дни 1–3. С 1 до указанного конца не принимается часть исполнения. Возможна вторая независимая запись о препятствии на первой единице со 2 до 4.
Поля фактов · sizeN:первая запись охватывает;untilN:конец;extra:вторая запись
Поля ведомости · charge:начислено;excluded:исключено единиц за дни;coverN:кредитор просрочил на 2
Частичное препятствие даёт 4 вместо 2 при полном. При пересечении дней исключается объединение, один и тот же день одной единицы дважды не вычитается.
Единичная ставка служит наблюдению базы. Дальнейшей капитализации нет. -/
def docketKey : String := "Срок по графику наступил 1. Договор 0, обязательство 1 на две единицы, должник 3, кредитор 4. Препятствие 5 состоит в непринятии надлежащего исполнения на первую или обе единицы. Лицо 3 могло исполнить. Начало включается, конец не включается. · Перекрытие препятствий в денежном расчёте"

def inputs : List Input :=
  [hearing docketKey [1,3,0] 3 10 0,
   hearing docketKey [2,3,0] 3 10 0,
   hearing docketKey [1,2,0] 3 10 0,
   hearing docketKey [1,4,0] 3 10 0,
   hearing docketKey [1,3,1] 3 10 0,
   hearing docketKey [2,3,1] 3 10 0,
   hearing docketKey [2,4,1] 3 10 0,
   hearing docketKey [1,2,1] 3 10 0]

def actual (ev : Input) : Outcomes :=
  let sizeN := ev.history.2.getD 0 0
  let untilN := ev.history.2.getD 1 0
  let extra := ev.history.2.getD 2 0
  let c := history sizeN 1 untilN
  let added := (history 1 2 4).barriers.map fun row => {row with id := 8}
  let z := {c with barriers := c.barriers ++ (if on extra then added else [])}
  match z.useInterest 0 3 ev.knownThrough (fun _ base => .ok (.whole base)),z.position z.whole (atDay 2) ev.knownThrough with
  | .ok n,.ok p => one [n,6-n,p.creditorDefault.certain]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let sizeN := ev.history.2.getD 0 0
  let untilN := ev.history.2.getD 1 0
  let extra := ev.history.2.getD 2 0
  let a := sizeN
  let b := max (if untilN>2 then sizeN else 0) extra
  let c := max (if untilN>3 then sizeN else 0) extra
  one [6-(a+b+c),a+b+c,b]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [charge,excluded,coverN] =>
    charge+excluded==6 && coverN≤2 && coverN≤excluded
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[4,2,1]],[[2,4,2]],[[5,1,0]],[[3,3,1]],[[3,3,1]],[[1,5,2]],[[0,6,2]],[[3,3,1]]] := by
  rw [trial.replay checked]
  rfl
end P245

end Obligations.Audit.Trial272.Hindrance
