import Audit.Trial272.Kernel
import Audit.BookCessionRiskSale
import Audit.BookPointClaimsTerms
import Audit.BookRemitPool
import Audit.BookRemitTests

namespace Obligations.Audit.Trial272.Trading
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer ClaimTransfer.Bargain BookCessionRisk
def emptySales : Book String String String :=
  {b with history := {b.history with payments := [],notices := []},evidence := []}

namespace P186
/- 4.10/1 · 231:30 · Obligations.Audit.BookPointClaims.price
Продажа автомобиля А. Цена автомобиля 10000, требование «цена А», договор уступки У заключён 4, цена уступки 7000. В первых двух опытах журнал исполнения покупателя автомобиля пуст. Во втором расчёте сторон он включён явно. · Вторая часть цены и остаток права
Сарбаш о договорном основании. Арифметика переплаты и идентификация платежей из модели.
Платёж за уступку 3000 в день 5. Второй платёж 7 может быть отнесён к иной редакции. Переход при полной оплате.
Поля фактов · second:взнос 7;versionN:редакция взноса;cut:срез
Поля ведомости · cash:получено цены;due:долг приобретателя;over:избыток;assigned:требование у фонда;old:требование у продавца
При 6999 остаётся долг 1 и всё право у продавца, при 7001 сверх цены получена 1, право перешло целиком.
Сумма сверх цены посчитана без вывода о правовом основании её возврата. -/
def docketKey : String := "Продажа автомобиля А. Цена автомобиля 10000, требование «цена А», договор уступки У заключён 4, цена уступки 7000. В первых двух опытах журнал исполнения покупателя автомобиля пуст. Во втором расчёте сторон он включён явно. · Вторая часть цены и остаток права"

def inputs : List Input :=
  [hearing docketKey [4000,1] 7 25 0,
   hearing docketKey [4000,1] 6 25 0,
   hearing docketKey [4001,1] 7 25 0,
   hearing docketKey [3999,1] 7 25 0,
   hearing docketKey [4000,2] 7 25 0,
   hearing docketKey [4000,1] 4 25 0]

def actual (ev : Input) : Outcomes :=
  let second := ev.history.2.getD 0 0
  let versionN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let xs := b.facts.payments.map fun row =>
    if row.time.day == 7 then {row with event := {row.event with units := second,version := if versionN==1 then b.contract.version else "иная"}} else row
  let doc := {emptySales with facts := {b.facts with payments := xs}}
  match doc.atTime (t cut) (t 25) with
  | .ok s =>
    match s.consideration,s.positions.head? with
    | some p,some q => if q.right == right.claim.id then one [p.received,p.balance.getD 99,p.excess.getD 99,q.assigned,q.original] else []
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let second := ev.history.2.getD 0 0
  let versionN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let n := (if cut≥5 then 3000 else 0)+(if versionN==1 && cut≥7 then second else 0)
  let x := if n≥7000 then 10000 else 0
  one [n,7000-n,n-7000,x,10000-x]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [cash,due,over,assigned,old] =>
    old+assigned==10000 && 7000+over==cash+due && (over==0 || due==0) && (due==0)==(assigned==10000)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[7000,0,0,10000,0]],[[3000,4000,0,0,10000]],[[7001,0,1,10000,0]],[[6999,1,0,0,10000]],[[3000,4000,0,0,10000]],[[0,7000,0,0,10000]]] := by
  rw [trial.replay checked]
  rfl

theorem settlement (p : Consideration String) (h : p.total = some 7000) :
    p.balance = some (7000-p.received) ∧ p.excess = some (p.received-7000) ∧
    7000+(p.received-7000)=p.received+(7000-p.received) := BookPointClaims.price p 7000 h
end P186

namespace P187
/- 4.10/2 · 232:42 · Obligations.Audit.BookPointClaims.agreed
Продажа автомобиля А. Цена автомобиля 10000, требование «цена А», договор уступки У заключён 4, цена уступки 7000. В первых двух опытах журнал исполнения покупателя автомобиля пуст. Во втором расчёте сторон он включён явно. · Договорная дата и специальная норма
Сарбаш о допустимом моменте перехода. Дни специальной нормы условны.
Долг 10000 уже возник, соглашение с датой перехода. Специальная норма при наличии переносит переход на 9.
Поля фактов · startN:оговорённая дата;statN:специальная норма;cut:срез
Поля ведомости · ruleN:1 договор 2 закон;old:у продавца;assigned:у фонда;priceDue:остаток цены
Соглашение может передать всё право до оплаты цены. Приоритет специальной даты сохраняется и при позднем договорном сроке.
Не обследованы неизвестная специальная норма и спор о подписании акта. -/
def docketKey : String := "Продажа автомобиля А. Цена автомобиля 10000, требование «цена А», договор уступки У заключён 4, цена уступки 7000. В первых двух опытах журнал исполнения покупателя автомобиля пуст. Во втором расчёте сторон он включён явно. · Договорная дата и специальная норма"

def inputs : List Input :=
  [hearing docketKey [6,0] 6 25 0,
   hearing docketKey [6,1] 6 25 0,
   hearing docketKey [7,0] 6 25 0,
   hearing docketKey [7,0] 7 25 0,
   hearing docketKey [6,1] 8 25 0,
   hearing docketKey [6,1] 9 25 0,
   hearing docketKey [12,1] 9 25 0,
   hearing docketKey [12,0] 9 25 0]

def actual (ev : Input) : Outcomes :=
  let startN := ev.history.2.getD 0 0
  let statN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let c := {b.contract with closing := .underContract (.notBefore (t startN)),statute := if on statN then some ("закон",some (.notBefore (t 9))) else none}
  let doc := {emptySales with contract := c}
  match doc.atTime (t cut) (t 25) with
  | .ok s =>
    match s.positions.head? with
    | some q => if q.right == right.claim.id then one [if q.instrument==some .statute then 2 else if q.instrument==some .contract then 1 else 0,q.original,q.assigned,(s.consideration.bind Consideration.balance).getD 99] else []
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let startN := ev.history.2.getD 0 0
  let statN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let x := 10000 * bit (cut≥(if statN==0 then startN else 9))
  one [statN+1,10000-x,x,if cut<7 then 4000 else 0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let statN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  match sheet with
  | [ruleN,old,assigned,priceDue] =>
    old+assigned==10000 && ruleN==statN+1 && (priceDue==0)==(cut≥7)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,10000,4000]],[[2,10000,0,4000]],[[1,10000,0,4000]],[[1,0,10000,0]],[[2,10000,0,0]],[[2,0,10000,0]],[[2,0,10000,0]],[[1,10000,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P187

namespace P188
/- 4.10/3 · 233:31 · Obligations.Audit.BookRemit.exact
Продажа автомобиля А. Цена автомобиля 10000, требование «цена А», договор уступки У заключён 4, цена уступки 7000. В первых двух опытах журнал исполнения покупателя автомобиля пуст. Во втором расчёте сторон он включён явно. · Сколько из двух поступлений передать фонду
Сарбаш о передаче полученного. Реконструкция допустимого интервала при неполноте данных.
Должник перечислил прежнему кредитору 2000 до уведомления и 1500 после него. Уже переданы 800 и 1000. О подтверждении второго поступления стало известно 12.
Поля фактов · qual:подтверждено;lotN:1 второе поступление 2 постороннее;partN:1 половина;seen:известно по
Поля ведомости · lo:минимум;hi:максимум;sent:передано;debt:остаток по автомобилю;fixedN:сумма установлена
Появление своего подтверждения сужает интервал 1200…1700. Для половины оба предела 200, так как переданные 1000 покрывают даже половину 1500.
Точный интервал по независимым поступлениям. Общий лимит на несколько платежей изменил бы множество допустимых сочетаний. -/
def docketKey : String := "Продажа автомобиля А. Цена автомобиля 10000, требование «цена А», договор уступки У заключён 4, цена уступки 7000. В первых двух опытах журнал исполнения покупателя автомобиля пуст. Во втором расчёте сторон он включён явно. · Сколько из двух поступлений передать фонду"

def inputs : List Input :=
  [hearing docketKey [1500,1,0] 11 11 0,
   hearing docketKey [1500,1,0] 11 12 0,
   hearing docketKey [0,1,0] 11 12 0,
   hearing docketKey [1250,1,0] 11 12 0,
   hearing docketKey [1500,2,0] 11 12 0,
   hearing docketKey [1500,1,1] 11 11 0,
   hearing docketKey [1500,1,1] 11 12 0]

def actual (ev : Input) : Outcomes :=
  let qual := ev.history.2.getD 0 0
  let lotN := ev.history.2.getD 1 0
  let partN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  let info := b.evidence.map fun e => {e with qualified := qual,receipt := if lotN==1 then e.receipt else "чужой"}
  let doc := {b with evidence := info,contract := {b.contract with collections := if on partN then BookRemit.half else .all}}
  match doc.atTime (t 11) (t seen) with
  | .ok s =>
    match s.positions.head? with
    | some p =>
      match p.collected with
      | .ok q => if p.right == right.claim.id then one [q.least,q.most,q.handed,p.assigned,bit (q.balance.toOption.isSome)] else []
      | _ => []
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let qual := ev.history.2.getD 0 0
  let lotN := ev.history.2.getD 1 0
  let partN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  let knownN := lotN==1 && seen≥12
  let due := fun n : Nat => (2000/(partN+1)-800)+(n/(partN+1)-1000)
  let x := due (if knownN then qual else 0)
  let y := due (if knownN then qual else 1500)
  one [x,y,800+1000,10000-1000-1000-2000-1000,bit (x==y)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [lo,hi,sent,debt,fixedN] =>
    lo≤hi && hi+sent≤3500 && debt+5000==10000 && (fixedN==1)==(lo==hi)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1200,1700,1800,5000,0]],[[1700,1700,1800,5000,1]],[[1200,1200,1800,5000,1]],[[1450,1450,1800,5000,1]],[[1200,1700,1800,5000,0]],[[200,200,1800,5000,1]],[[200,200,1800,5000,1]]] := by
  rw [trial.replay checked]
  rfl

def beforeNotice : ClaimTransfer.AtOld :=
  ({credited := 2000} : ClaimTransfer.AtOld).handOver 800 0
def afterNotice : ClaimTransfer.AtOld :=
  ({misdirected := 1500, possibleAssigned := 1500} : ClaimTransfer.AtOld).handOver 0 1000
theorem sentOnce : beforeNotice.forwarded + afterNotice.forwarded = 1800 := by rfl
theorem everyMiddle (z : Nat) : BookRemit.Feasible .all [beforeNotice,afterNotice] z ↔ 1200 ≤ z ∧ z ≤ 1700 := by
  rw [BookRemit.exact]
  rfl
end P188

end Obligations.Audit.Trial272.Trading
