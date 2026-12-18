import Audit.Trial272.Kernel
import Audit.BookPayerDefects
import Audit.BookPayerMethods
import Audit.BookPayerOffer
import Audit.BookPayerShares
import Audit.BookPayerTests

namespace Obligations.Audit.Trial272.Payer
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookPayer ThirdPartyPayment
def mandate : Nat → Circumstance
  | 0 => .absent
  | 1 => .existsButNotKnowable
  | _ => .creditorKnewOrShouldKnow
def duties (o : Offer313) (neighbour refused : Bool) :=
  one [bit (author o neighbour),bit o.mustAccept,bit (o.creditorInDefault refused)]

namespace P026
/- 2.7/1 · 52:32 · Obligations.Audit.BookPayer.extension
Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Уплата 100 по поручению должника
Сарбаш о возложении. Отдельно проверяется просрочка кредитора с учётом осведомлённости по поздней практике.
Денежный долг ещё не просрочен, риска утраты права нет. Поручение 2 известно, 1 было, но не могло быть известно, 0 отсутствует. Предлагает посторонний без специального интереса.
Поля фактов · trust:поручение;proper:иначе надлежащее;reject:отказ
Поля ведомости · book:приём по книге;base:приём по общей модели;lateC:просрочка 20 по поздней практике
При поручении подходы к принятию совпадают. Неизвестность возложения меняет просрочку при отказе, сохраняя обязанность принять.
Правильность суммы 100 и иные условия платежа сведены в отдельную квалификацию. Внутреннее требование 30 здесь не вычисляется. -/
def docketKey : String := "Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Уплата 100 по поручению должника"

def inputs : List Input :=
  [hearing docketKey [2,1,1] 20 20 0,
   hearing docketKey [0,1,1] 20 20 0,
   hearing docketKey [1,1,1] 20 20 0,
   hearing docketKey [2,0,1] 20 20 0,
   hearing docketKey [2,1,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let trust := ev.history.2.getD 0 0
  let proper := ev.history.2.getD 1 0
  let reject := ev.history.2.getD 2 0
  let o : Offer313 := ⟨.money false,mandate trust,.absent,false,on proper⟩
  duties o false (on reject)

def separate (ev : Input) : Outcomes :=
  let trust := ev.history.2.getD 0 0
  let proper := ev.history.2.getD 1 0
  let reject := ev.history.2.getD 2 0
  let yes := proper*bit (trust>0)
  one [yes,yes,reject*proper*bit (trust==2)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [book,base,lateC] =>
    lateC ≤ base && base ≤ book && base == book
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1]],[[0,0,0]],[[1,1,0]],[[0,0,0]],[[1,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P026

namespace P027
/- 2.7/2 · 54:20 · Obligations.Audit.BookPayer.garden_cases
Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Сосед оплачивает 100 за садовый участок
Специальный пример Сарбаша на с. 54 и базовая модель. Просрочка кредитора по отдельному позднему критерию.
Возложения нет. Установлен интерес соседа в обстоятельствах книги, отсутствует угроза утраты права при обращении взыскания. Срок 8, просрочка с 9. Предложение до срока разрешено.
Поля фактов · day:предложено;neighbour:случай соседа;refuse:отказ
Поля ведомости · book:приём по книге;base:приём по общей модели;lateC:просрочка 20 по поздней практике
До просрочки обязанность принять в данном примере есть только у автора. После просрочки достаточно денежного характера долга. Замена соседа больше не меняет приём.
Сравниваются разные основания и разные трактовки. Интерес соседа не распространён на любой мотив. -/
def docketKey : String := "Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Сосед оплачивает 100 за садовый участок"

def inputs : List Input :=
  [hearing docketKey [8,1,1] 20 20 0,
   hearing docketKey [8,0,1] 20 20 0,
   hearing docketKey [9,1,1] 20 20 0,
   hearing docketKey [9,0,1] 20 20 0,
   hearing docketKey [9,1,0] 20 20 0,
   hearing docketKey [7,1,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let neighbour := ev.history.2.getD 1 0
  let refuse := ev.history.2.getD 2 0
  let o := garden (decide (day > 8))
  duties o (on neighbour) (on refuse)

def separate (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let neighbour := ev.history.2.getD 1 0
  let refuse := ev.history.2.getD 2 0
  if day ≥ 9 then one [1,1,refuse] else one [neighbour,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [book,base,lateC] =>
    lateC ≤ base && base ≤ book
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0]],[[0,0,0]],[[1,1,1]],[[1,1,1]],[[1,1,0]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem bothSides : author (garden false) true = true ∧ (garden false).mustAccept = false :=
  ⟨garden_cases.1,garden_cases.2.1⟩
end P027

namespace P028
/- 2.7/3 · 55:43 · Obligations.Audit.BookPayer.personal
Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Исполнение заказа на работу 7 другим мастером
Сарбаш о личном исполнении. Просрочка кредитора отражена по дополнительному критерию проекта.
Неденежная работа. Возложение в кодах 0 нет, 1 скрыто, 2 известно. Отказ кредитора зафиксирован.
Поля фактов · personalOnly:требуется лично;trust:возложение;proper:качество
Поля ведомости · book:приём по книге;base:приём по общей модели;lateC:просрочка 20 по поздней практике
Обязанность самого мастера исключает и обязательный приём от 30, и просрочку кредитора. Снятие этого условия возвращает значение поручению.
Творческий или личный характер работы задан сторонней оценкой. -/
def docketKey : String := "Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Исполнение заказа на работу 7 другим мастером"

def inputs : List Input :=
  [hearing docketKey [1,2,1] 20 20 0,
   hearing docketKey [0,2,1] 20 20 0,
   hearing docketKey [1,1,1] 20 20 0,
   hearing docketKey [0,1,1] 20 20 0,
   hearing docketKey [0,0,1] 20 20 0,
   hearing docketKey [0,2,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let personalOnly := ev.history.2.getD 0 0
  let trust := ev.history.2.getD 1 0
  let proper := ev.history.2.getD 2 0
  let o : Offer313 := ⟨.nonmonetary,mandate trust,.absent,on personalOnly,on proper⟩
  duties o false true

def separate (ev : Input) : Outcomes :=
  let personalOnly := ev.history.2.getD 0 0
  let trust := ev.history.2.getD 1 0
  let proper := ev.history.2.getD 2 0
  if proper == 0 || personalOnly == 1 then one [0,0,0]
  else one [bit (trust>0),bit (trust>0),bit (trust==2)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let personalOnly := ev.history.2.getD 0 0
  match sheet with
  | [book,base,lateC] =>
    lateC ≤ base && base ≤ book && book * personalOnly == 0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,0]],[[1,1,1]],[[0,0,0]],[[1,1,0]],[[0,0,0]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P028

namespace P029
/- 2.7/4 · 57:5 · Obligations.Audit.BookPayer.offset_exact
Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Погашение третьим лицом встречного требования за покупателя
Сарбаш о способе исполнения. Дата зачёта по правилам совместной готовности из гл. 6.
Первая продажа 7 на 1 рубль со сроком 8. Единицы копейки. Вторая 8 вне заявления. Активное требование 30 к продавцу 20 со сроком 10. Возложение известно либо отсутствует, просрочки при предложении нет.
Поля фактов · trust:возложение;received:получено;bar:запрет;activeAmt:встречная сумма;cut:срез
Поля ведомости · fromDay:отнесение;amount:прекращено;price:остаток у 20;counter:остаток у 30;acquired:право 30 против 10
Даже при готовности в день 10 заявление дня 14 видно лишь с 14-го. По получении зачёт относится к 10-му. Обе суммы снижаются поровну.
Основание участия фиксируется на день предложения. При отсутствии поручения иных оснований нет. При позднем получении не переоценивается просрочка. -/
def docketKey : String := "Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Погашение третьим лицом встречного требования за покупателя"

def inputs : List Input :=
  [hearing docketKey [1,14,0,80] 14 20 0,
   hearing docketKey [1,14,0,80] 13 20 0,
   hearing docketKey [1,14,1,80] 14 20 0,
   hearing docketKey [0,14,0,80] 14 20 0,
   hearing docketKey [1,14,0,120] 14 20 0,
   hearing docketKey [1,8,0,80] 14 20 0,
   hearing docketKey [1,8,0,80] 9 20 0,
   hearing docketKey [1,8,0,80] 10 20 0,
   hearing docketKey [1,13,0,80] 13 20 0,
   hearing docketKey [1,15,0,80] 14 20 0]

def sales : PaymentAllocation.Sales Nat Nat Nat :=
  ⟨20,10,⟨7,71,1,8,.unsecured⟩,⟨8,81,2,6,.unsecured⟩,by decide⟩
def saleCase (trust : Bool) : SubstitutePerformance.Case sales :=
  ⟨⟨sales.opening,{},{}⟩,.first,30,by decide,by decide,⟨.money false,if trust then .creditorKnewOrShouldKnow else .absent,.absent,false,true⟩,⟨false,rfl⟩,.statutoryTransfer,none⟩

def actual (ev : Input) : Outcomes :=
  let trust := ev.history.2.getD 0 0
  let received := ev.history.2.getD 1 0
  let bar := ev.history.2.getD 2 0
  let activeAmt := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let c := saleCase (on trust)
  let z : SubstitutePerformance.Setoff c := ⟨activeAmt,10,.received received,on bar⟩
  let e := offset z cut c.offer.mustAccept
  let amount := e.elim 0 RecipientPayment.AmountOnDay.amount
  match c.principalShares e with
  | .ok (some s) => one [e.elim 0 RecipientPayment.AmountOnDay.day,amount,c.total-amount,activeAmt-amount,s.performer]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let trust := ev.history.2.getD 0 0
  let received := ev.history.2.getD 1 0
  let bar := ev.history.2.getD 2 0
  let activeAmt := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let u := if cut < max received 10 || trust == 0 || bar == 1 then 0 else min 100 activeAmt
  one [10*bit (u>0),u,100-u,activeAmt-u,u]

def balance (ev : Input) (sheet : Record) : Bool :=
  let activeAmt := ev.history.2.getD 3 0
  let cut := ev.cut.day
  match sheet with
  | [fromDay,amount,price,counter,acquired] =>
    price+amount == 100 && counter+amount == activeAmt && acquired == amount && fromDay ≤ cut
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[10,80,20,0,80]],[[0,0,100,80,0]],[[0,0,100,80,0]],[[0,0,100,80,0]],[[10,100,0,20,100]],[[10,80,20,0,80]],[[0,0,100,80,0]],[[10,80,20,0,80]],[[10,80,20,0,80]],[[0,0,100,80,0]]] := by
  rw [trial.replay checked]
  rfl
end P029

namespace P030
/- 2.7/5 · 58:27 · Obligations.Audit.BookPayer.moved_exact
Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Какую часть основного долга приобретает заплативший 30
Сарбаш о внутренних отношениях. Распределение по частям долга связано с гл. 2 § 14, перенос всех компонентов не предполагается.
Издержки 10, проценты за пользование 5, основная сумма 35, проценты за просрочку 4. Основание 0 самостоятельный интерес, 1 дарение, 2 уплата собственного долга. Один подтверждённый платёж.
Поля фактов · paid:уплачено;basis:основание
Поля ведомости · movedAmt:покрыто всего;original:главное у 20;acquired:главное у 30;balance:всего у 20;extra:не распределено
Первые 15 не меняют главного долга. Следующая единица переходит 30 только при самостоятельном интересе. Переплата права не увеличивает.
Приобретение иных компонентов и права по отдельному соглашению не включены. -/
def docketKey : String := "Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Какую часть основного долга приобретает заплативший 30"

def inputs : List Input :=
  [hearing docketKey [25,0] 20 20 0,
   hearing docketKey [25,1] 20 20 0,
   hearing docketKey [25,2] 20 20 0,
   hearing docketKey [15,0] 20 20 0,
   hearing docketKey [16,0] 20 20 0,
   hearing docketKey [54,0] 20 20 0,
   hearing docketKey [60,0] 20 20 0,
   hearing docketKey [0,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let basis := ev.history.2.getD 1 0
  let d := PaymentComponents.Debt.mk 10 5 35 4
  let p := PaymentComponents.statutory
  let b : SarbashBasis := match basis with | 0 => .independentUncompensatedInterest | 1 => .agreedGift | _ => .dischargesOwnDebt
  let a := d.settle paid p
  one [(moved d paid p).total,a.remaining.principal,(shares d paid p b).performer,a.remaining.total,a.unapplied]

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let basis := ev.history.2.getD 1 0
  let u := min 35 (paid-15)
  one [min paid 54,35-u,if basis == 0 then u else 0,54-paid,paid-54]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  match sheet with
  | [movedAmt,original,acquired,balance,extra] =>
    movedAmt + balance == 54 && movedAmt+extra == paid && original+acquired ≤ 35
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[25,25,10,29,0]],[[25,25,0,29,0]],[[25,25,0,29,0]],[[15,35,0,39,0]],[[16,34,1,38,0]],[[54,0,35,0,0]],[[54,0,35,0,6]],[[0,35,0,54,0]]] := by
  rw [trial.replay checked]
  rfl
end P030

namespace P031
/- 2.7/6 · 61:15 · Obligations.Audit.BookPayer.separate_claims
Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Кто отвечает за дефект вещи 71 и кто за задержку продавца
Сарбаш с учётом возложения и собственной просрочки. 0 системное чтение, 1 изолированная цитата с. 62 для сравнения.
Продавец 10, покупатель 20, исполнитель 30. Передача к дню 8. Специальная ответственность исполнителя задана отдельно от факта возложения.
Поля фактов · trust:возложение;direct:прямая ответственность;bad:дефект;day:доставка;own:задержка продавца;mode:прочтение
Поля ведомости · defect:за дефект;delay:за задержку;days:период второй претензии
При возложении и отсутствии специального основания меняется ответчик за недостаток. Ответчик за собственную задержку продавца сохраняется. Нулевая задержка убирает только второе требование.
Не суммируются убытки за два нарушения. Изолированная цитата является предметом сравнения, а не самостоятельным выводом автора. -/
def docketKey : String := "Должник 10 и кредитор 20. Действует посторонний 30. Суммы и предмет каждого исполнения указаны в деле · Кто отвечает за дефект вещи 71 и кто за задержку продавца"

def inputs : List Input :=
  [hearing docketKey [0,0,1,10,1] 20 20 0,
   hearing docketKey [1,0,1,10,1] 20 20 0,
   hearing docketKey [1,1,1,10,1] 20 20 0,
   hearing docketKey [0,0,1,8,1] 20 20 0,
   hearing docketKey [0,0,0,10,1] 20 20 0,
   hearing docketKey [0,0,1,10,0] 20 20 0,
   hearing docketKey [1,0,1,10,1] 20 20 1,
   hearing docketKey [1,1,1,10,1] 20 20 1]

def actual (ev : Input) : Outcomes :=
  let trust := ev.history.2.getD 0 0
  let direct := ev.history.2.getD 1 0
  let bad := ev.history.2.getD 2 0
  let day := ev.history.2.getD 3 0
  let own := ev.history.2.getD 4 0
  let mode := ev.reading
  let s : Sale Nat Nat := ⟨10,20,71,100⟩
  let c : DefectiveDelivery.DeliveryCase s := ⟨30,by decide,by decide,mandate trust,on direct,8,day,on bad,on own⟩
  let f := if mode == 0 then c.forDefect else literal c
  one [f.getD 0,c.forOwnDelay.getD 0,if c.forOwnDelay.isSome then day-8 else 0]

def separate (ev : Input) : Outcomes :=
  let trust := ev.history.2.getD 0 0
  let direct := ev.history.2.getD 1 0
  let bad := ev.history.2.getD 2 0
  let day := ev.history.2.getD 3 0
  let own := ev.history.2.getD 4 0
  let mode := ev.reading
  let who := if trust == 1 && direct == 0 && mode == 0 then 10 else 30
  let n := own*(day-8)
  one [bad*who,10*bit (n>0),n]

def balance (ev : Input) (sheet : Record) : Bool :=
  let bad := ev.history.2.getD 2 0
  let day := ev.history.2.getD 3 0
  match sheet with
  | [defect,delay,days] =>
    delay == 10*bit (days>0) && (defect == 0 || bad == 1) && days ≤ day-8
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[30,10,2]],[[10,10,2]],[[30,10,2]],[[30,0,0]],[[0,10,2]],[[30,0,0]],[[30,10,2]],[[30,10,2]]] := by
  rw [trial.replay checked]
  rfl
end P031

end Obligations.Audit.Trial272.Payer
