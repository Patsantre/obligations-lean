import Audit.Trial272.Kernel
import Audit.BookDemandGroup
import Audit.BookDemandHistory
import Audit.PluralConsistency

namespace Obligations.Audit.Trial272.Demand
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PluralObligation BookDemand
def initial : Ledger 2 100 := Account.start _
def history (cashAmt award : Nat) : List (Account.ExternalEvent 2) :=
  [.judgment 0 award,.satisfied 0 cashAmt]

namespace P060
/- 2.20/1 · 93:36 · Obligations.Audit.BookDemand.any_group
20 против солидарных должников 10 и 11. Один долг 7 на 100. Индекс 0 соответствует 10, индекс 1 соответствует 11. Судебное решение против 10 и получение денег от него учитываются раздельно · Обращение к одному или двум после получения части долга
Сарбаш, обращение к любой непустой группе в пределах единого остатка.
После решения о 100 и единственной выплаты направлены одинаковые требования. Адресаты 1 только 10, 2 оба. Отсутствие отправления оставлено вне области. Получения по новым требованиям нет.
Поля фактов · paid:получено;size:адресаты;k:потребовано с каждого
Поля ведомости · valid:в пределах;count:допустимых адресатов;limit:предельное получение по запросу;rest:общий остаток
Два запроса по 60 допустимы при общем остатке 60. Само направление не обнуляет остаток. При 61 предел нарушен даже для одного.
Истребованное с каждого не превращается в две самостоятельные суммы. Запрос сверх предела отмечен целиком. -/
def docketKey : String := "20 против солидарных должников 10 и 11. Один долг 7 на 100. Индекс 0 соответствует 10, индекс 1 соответствует 11. Судебное решение против 10 и получение денег от него учитываются раздельно · Обращение к одному или двум после получения части долга"

def inputs : List Input :=
  [hearing docketKey [40,2,60] 20 20 0,
   hearing docketKey [40,2,61] 20 20 0,
   hearing docketKey [40,1,60] 20 20 0,
   hearing docketKey [41,2,60] 20 20 0,
   hearing docketKey [40,2,0] 20 20 0,
   hearing docketKey [0,2,60] 20 20 0,
   hearing docketKey [100,2,60] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let size := ev.history.2.getD 1 0
  let k := ev.history.2.getD 2 0
  let before := replay initial (history paid 100)
  let who : List (Fin 2) := if size == 1 then [0] else [0,1]
  let es := sendTo who k
  let ok := k > 0 && need es ≤ before.remaining
  let after := replay before es
  one [bit ok,if ok then es.length else 0,if ok then min k after.remaining else 0,after.remaining]

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let size := ev.history.2.getD 1 0
  let k := ev.history.2.getD 2 0
  let n := bit (paid+k ≤ 100 && k != 0)
  one [n,n*size,n*k,100-paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  let size := ev.history.2.getD 1 0
  match sheet with
  | [valid,count,limit,rest] =>
    rest+paid==100 && limit ≤ rest && count == size*valid
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,2,60,60]],[[0,0,0,60]],[[1,1,60,60]],[[0,0,0,59]],[[0,0,0,60]],[[1,2,60,100]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem bound (a : Ledger 2 100) (k : Nat) :
    valid a (sendTo [0,1] k) ↔ 0 < k ∧ k ≤ a.remaining := any_group a 0 [1] k
end P060

namespace P061
/- 2.20/2 · 95:11 · Obligations.Audit.BookDemand.exact_threshold
20 против солидарных должников 10 и 11. Один долг 7 на 100. Индекс 0 соответствует 10, индекс 1 соответствует 11. Судебное решение против 10 и получение денег от него учитываются раздельно · Первый запрос, решение, платёж и следующий запрос к 11
Сарбаш, сохраняющееся требование до удовлетворения. Формула минимального остатка из проекта.
Запрошено 80 у 10. После присуждения 80 получены деньги, затем обращение к 11. Вариант без судебного акта допускает добровольную уплату.
Поля фактов · paid:уплата;nextAmt:второй запрос;order:есть решение
Поля ведомости · minimum:необходимый исходный остаток;ok:цепочка допустима;remaining:остаток после поступления;other:максимум к 11
Порог равен максимуму первого запроса и суммы уплаченного со вторым запросом. Удаление судебного акта не меняет порога. Нулевой запрос не проходит проверку положительности.
Недопустимая последовательность не восстанавливает платёж и не создаёт дополнительного долга. -/
def docketKey : String := "20 против солидарных должников 10 и 11. Один долг 7 на 100. Индекс 0 соответствует 10, индекс 1 соответствует 11. Судебное решение против 10 и получение денег от него учитываются раздельно · Первый запрос, решение, платёж и следующий запрос к 11"

def inputs : List Input :=
  [hearing docketKey [40,60,1] 20 20 0,
   hearing docketKey [40,61,1] 20 20 0,
   hearing docketKey [40,60,0] 20 20 0,
   hearing docketKey [30,60,1] 20 20 0,
   hearing docketKey [40,30,1] 20 20 0,
   hearing docketKey [40,0,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let nextAmt := ev.history.2.getD 1 0
  let order := ev.history.2.getD 2 0
  let decision : List (Account.ExternalEvent 2) := if on order then [.judgment 0 80] else []
  let es := [.demand 0 80] ++ decision ++ [.satisfied 0 paid,.demand 1 nextAmt]
  let state := replay initial es
  one [need es,bit (nextAmt>0 && need es ≤ initial.remaining),state.remaining,state.claimAmount 1]

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let nextAmt := ev.history.2.getD 1 0
  one [max 80 (paid+nextAmt),bit (nextAmt>0 && nextAmt ≤ 100-paid),100-paid,100-paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  match sheet with
  | [minimum,ok,remaining,other] =>
    remaining+paid==100 && other==remaining && (ok==0 || minimum≤100)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[100,1,60,60]],[[101,0,60,60]],[[100,1,60,60]],[[90,1,70,70]],[[80,1,60,60]],[[80,0,60,60]]] := by
  rw [trial.replay checked]
  rfl
end P061

namespace P062
/- 2.21/§ · 96:4 · Obligations.Audit.PluralConsistency.personal_event_preserves_other
20 против солидарных должников 10 и 11. Один долг 7 на 100. Индекс 0 соответствует 10, индекс 1 соответствует 11. Судебное решение против 10 и получение денег от него учитываются раздельно · Возражение о давности только должника 10
Сарбаш, ст. 308 в модели. Отдельно учитывается общий порок.
Проверяются по 60 к каждому из солидарных должников. Срок мог истечь лишь у 10, об этом заявляет он. Оба требования действительны, если нет общего возражения. Запросы не складываются.
Поля фактов · expired:истёк срок 10;plea:заявлено 10;common:общее возражение;paid:поступило
Поля ведомости · a:проходит к 10;b:проходит к 11;rest:материальный остаток
Заявление после истечения срока снимает возможность удовлетворения запроса к 10 по этому основанию. Общий порок и недостаточный остаток касаются обоих.
Не проверяются приостановление давности, восстановление и иные возражения. -/
def docketKey : String := "20 против солидарных должников 10 и 11. Один долг 7 на 100. Индекс 0 соответствует 10, индекс 1 соответствует 11. Судебное решение против 10 и получение денег от него учитываются раздельно · Возражение о давности только должника 10"

def inputs : List Input :=
  [hearing docketKey [1,1,0,40] 20 20 0,
   hearing docketKey [1,0,0,40] 20 20 0,
   hearing docketKey [0,1,0,40] 20 20 0,
   hearing docketKey [1,1,1,40] 20 20 0,
   hearing docketKey [1,1,0,41] 20 20 0,
   hearing docketKey [1,1,0,0] 20 20 0,
   hearing docketKey [1,0,1,40] 20 20 0]

def file (k : Nat) (expired blockAll : Bool) : PluralConsistency.History 2 :=
  ⟨by decide,100,⟨true,false,false,false⟩,[(atDay 8,.satisfied 0 k)],fun i => ⟨True,expired = true ∧ i = 0,False⟩,blockAll = true⟩

def actual (ev : Input) : Outcomes :=
  let expired := ev.history.2.getD 0 0
  let plea := ev.history.2.getD 1 0
  let common := ev.history.2.getD 2 0
  let paid := ev.history.2.getD 3 0
  let s := PluralConsistency.ledger (file paid (on expired) (on common)) ev.cut
  let check := fun i => 60 ≤ s.claimAmount i && !on common && !(on expired && on plea && i == 0)
  one [bit (check 0),bit (check 1),s.remaining]

def separate (ev : Input) : Outcomes :=
  let expired := ev.history.2.getD 0 0
  let plea := ev.history.2.getD 1 0
  let common := ev.history.2.getD 2 0
  let paid := ev.history.2.getD 3 0
  let b := bit (paid ≤ 40 && common == 0)
  one [b*(1-expired*plea),b,100-paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 3 0
  match sheet with
  | [a,b,rest] =>
    a ≤ b && rest+paid==100 && (b==0 || rest≥60)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,60]],[[1,1,60]],[[1,1,60]],[[0,0,60]],[[0,0,59]],[[0,1,100]],[[0,0,60]]] := by
  rw [trial.replay checked]
  rfl

theorem second (k : Nat) (x y : Bool) :
    let h := file k x y
    let l := PluralConsistency.ledger h (atDay 20)
    l.passesClaimChecks (SeveralDebtors.record h.facts 0 .limitationPleaded) h.commonDefence 1 60 ↔
    l.passesClaimChecks h.facts h.commonDefence 1 60 :=
  PluralConsistency.personal_event_preserves_other (file k x y) (atDay 20) 0 1 (by decide) .limitationPleaded 60
end P062

end Obligations.Audit.Trial272.Demand
