import Audit.Trial272.Kernel
import Audit.BookYieldPeriod
import Audit.BookYieldTests
import Audit.MaintenanceConsistency
import Audit.PerformanceCostConsistency

namespace Obligations.Audit.Trial272.Service
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open InterestForUse PaymentComponents

namespace P046
/- 2.12/1 · 76:19 · Obligations.Audit.BookYield.charges
Плата за один день пользования 2100 по первой продаже
Сарбаш, первоначальный режим ст. 317.1 в казусе проекта. Ставки учебные. Иные редакции в эту строку не включены.
Обычный год, округление половины вверх. Коды ставки 0 сведений нет, 1 явная нулевая, остальные в базисных пунктах. Договорная ставка имеет приоритет.
Поля фактов · both:оба предприниматели;exclude:исключена плата;refi:общая ставка;special:договорная
Поля ведомости · known:определена;amount:плата;hit:начислено 20
На обоих концах интервала 33893–35630 получается 20. Соседние значения меняют начисление на единицу. Согласованный ноль отличен от отсутствия сведений.
Не выводится обязанность из более поздней редакции. Сумма 2100 и расчётный период взяты из BookYield.assess. -/
def docketKey : String := "Плата за один день пользования 2100 по первой продаже"

def inputs : List Input :=
  [hearing docketKey [1,0,35000,0] 1 1 0,
   hearing docketKey [1,1,35000,0] 1 1 0,
   hearing docketKey [0,0,35000,0] 1 1 0,
   hearing docketKey [1,0,0,0] 1 1 0,
   hearing docketKey [1,0,35000,1] 1 1 0,
   hearing docketKey [1,0,33892,0] 1 1 0,
   hearing docketKey [1,0,33893,0] 1 1 0,
   hearing docketKey [1,0,35630,0] 1 1 0,
   hearing docketKey [1,0,35631,0] 1 1 0,
   hearing docketKey [1,0,0,35000] 1 1 0]

def asRate (n : Nat) := if n == 0 then none else some (if n == 1 then 0 else n)

def actual (ev : Input) : Outcomes :=
  let both := ev.history.2.getD 0 0
  let exclude := ev.history.2.getD 1 0
  let refi := ev.history.2.getD 2 0
  let special := ev.history.2.getD 3 0
  let f : BookYield.Facts := ⟨on both,on exclude,asRate refi,asRate special⟩
  match UseInterestConsistency.accrued (BookYield.assess f).history ev.cut.day with
  | .ok n => one [1,n,bit (n==20)]
  | .error .rateMissing => one [0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let both := ev.history.2.getD 0 0
  let exclude := ev.history.2.getD 1 0
  let refi := ev.history.2.getD 2 0
  let special := ev.history.2.getD 3 0
  if both==0 || exclude==1 then one [1,0,0] else
  let r := if special>0 then special else refi
  let x := if r≤1 then 0 else (2100*r+1825000)/3650000
  if r==0 then one [0,0,0] else one [1,x,bit (x==20)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [known,amount,hit] =>
    (hit==1)==(amount==20) && (known==1 || amount==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,20,1]],[[1,0,0]],[[1,0,0]],[[0,0,0]],[[1,0,0]],[[1,19,0]],[[1,20,1]],[[1,20,1]],[[1,21,0]],[[1,20,1]]] := by
  rw [trial.replay checked]
  rfl
end P046

namespace P047
/- 2.12/2 · 78:40 · Obligations.Audit.BookYield.increased
Капитализация прежних процентов по долгу 100
Сарбаш, оговорка о сложных процентах. Увеличение базы проверяется до расчёта за следующий период.
Код 0 обычное соглашение, 1 банковский вклад, 2 обе стороны ведут бизнес. Начислены 20 за пользование. Издержки 5, проценты за просрочку заданы отдельно. Оговорка есть.
Поля фактов · deal:отношение;n:присоединить;delay:просрочечные проценты
Поля ведомости · valid:пригодный расчёт;base:база;increment:увеличение
Обычное соглашение не увеличивает базу. 20 доступны в двух специальных случаях. Присоединение 21 отклоняется даже при наличии 9 за задержку.
Код недопуска означает завышенное задание. Он не утверждает нулевой размер долга. -/
def docketKey : String := "Капитализация прежних процентов по долгу 100"

def inputs : List Input :=
  [hearing docketKey [1,20,9] 20 20 0,
   hearing docketKey [0,20,9] 20 20 0,
   hearing docketKey [2,20,9] 20 20 0,
   hearing docketKey [1,21,9] 20 20 0,
   hearing docketKey [1,0,9] 20 20 0,
   hearing docketKey [1,20,0] 20 20 0,
   hearing docketKey [2,10,9] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let deal := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let delay := ev.history.2.getD 2 0
  let a : Agreement := if deal == 1 then .bankDeposit else if deal == 2 then .businessOfBoth else .ordinary
  let d : Debt := ⟨5,20,100,delay⟩
  match (Capitalization.stipulated a n).base d with
  | .ok x => one [1,x,x-d.principal]
  | .error .insufficientAccruedInterest => one [0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let deal := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  if deal==0 then one [1,100,0] else if n≤20 then one [1,100+n,n] else one [0,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let n := ev.history.2.getD 1 0
  match sheet with
  | [valid,base,increment] =>
    base==100*valid+increment && increment≤20 && increment≤n
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,120,20]],[[1,100,0]],[[1,120,20]],[[0,0,0]],[[1,100,0]],[[1,120,20]],[[1,110,10]]] := by
  rw [trial.replay checked]
  rfl
end P047

namespace P048
/- 2.13/§ · 79:23 · Obligations.Audit.MaintenanceConsistency.ledger_conserves
Содержание за два периода с ростом минимума
Сарбаш об индексации. Связь с переводом, назначением и очередностью в гл. 2 §§ 13–15.
Плательщик 10, получатель 20. Вред здоровью, дни 5 и 10, исходно 100. Минимум 100 и затем 110 при росте. Платёж поступает в банк 12, зачисление на счёт 13. Направление 0 отсутствует, 1 указан второй период. Издержки по второму периоду.
Поля фактов · growth:рост;mark:назначение;paid:переведено;cost:издержки;cut:срез
Поля ведомости · firstDebt:содержание 1;secondDebt:содержание 2;debit1:учтено 1;debit2:учтено 2;surplus:излишек
При росте второй платёж на 100 оставляет 10. С издержками 10 остаётся 20. Без назначения покрывается старый период. Излишек после обоих периодов виден отдельно.
Индексация по двум установленным минимумам, один перевод. В вариантах с назначением нет превышения назначенного долга. -/
def docketKey : String := "Содержание за два периода с ростом минимума"

def inputs : List Input :=
  [hearing docketKey [1,1,100,0] 12 20 0,
   hearing docketKey [1,0,100,0] 12 20 0,
   hearing docketKey [0,1,100,0] 12 20 0,
   hearing docketKey [1,1,100,0] 11 20 0,
   hearing docketKey [1,1,100,10] 12 20 0,
   hearing docketKey [1,0,220,0] 12 20 0,
   hearing docketKey [1,1,100,0] 13 20 0]

def grantAward (rise : Bool) (cost : Nat) : MaintenancePayments.Award Nat :=
  let low : MaintenanceIndexation.Minimum := ⟨.set ⟨100,by decide⟩,none⟩
  let high : MaintenanceIndexation.Minimum := if rise then ⟨.set ⟨110,by decide⟩,none⟩ else low
  ⟨10,20,.injuryToLifeOrHealth,100,⟨5,.subsistence low low 0,none,0,.exact⟩,⟨10,.subsistence low high 0,none,cost,.exact⟩,by change 5 < (10:Nat); decide⟩

def actual (ev : Input) : Outcomes :=
  let growth := ev.history.2.getD 0 0
  let mark := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let cost := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let a := grantAward (on growth) cost
  let t : MaintenancePayments.Transfer Nat Nat := ⟨⟨1,2,33,some 12,some 13⟩,paid,if on mark then .atPayment .second else .absent⟩
  match a.ledgerThrough [t] cut with
  | .error _ => []
  | .ok l =>
    match a.remaining l .first cut,a.remaining l .second cut with
    | .ok x,.ok y => one [x.principal,y.principal,l.credited.first,l.credited.second,l.unapplied]
    | _,_ => []

def separate (ev : Input) : Outcomes :=
  let growth := ev.history.2.getD 0 0
  let mark := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let cost := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let n := paid*bit (cut≥12)
  let a := if mark==1 then 0 else min n 100
  let b := min (100+growth*10+cost) (n-a)
  one [100-a,100+growth*10-(b-cost),a,b,n-a-b]

def balance (ev : Input) (sheet : Record) : Bool :=
  let growth := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 2 0
  let cost := ev.history.2.getD 3 0
  let cut := ev.cut.day
  match sheet with
  | [firstDebt,secondDebt,debit1,debit2,surplus] =>
    firstDebt+debit1==100 && secondDebt+(debit2-cost)==100+growth*10 && debit1+debit2+surplus==paid*bit (cut≥12)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[100,10,0,100,0]],[[0,110,100,0,0]],[[100,0,0,100,0]],[[100,110,0,0,0]],[[100,20,0,100,0]],[[0,0,100,110,10]],[[100,10,0,100,0]]] := by
  rw [trial.replay checked]
  rfl
end P048

namespace P049
/- 2.14/§ · 80:41 · Obligations.Audit.PerformanceCostConsistency.component_balance
Недостаточная уплата по долгу с издержками и двумя видами процентов
Сарбаш об очередности. Отдельно задано допустимое соглашение о приоритете основного долга.
Должник 10, продавец 20, долг 7. Издержки 10, пользование 5, основная сумма 35, задержка 4. Комиссия отправителя из гл. 2 § 3 взимается сверх переданного.
Поля фактов · cash:получено;fee:комиссия;firstMain:основной первым
Поля ведомости · cost:издержки;use:пользование;mainDebt:основной;delay:задержка;surplus:излишек;totalOut:расход плательщика
Очередность меняет остатки при той же общей сумме. Из комиссии ничего не засчитывается. За просрочку идут только единицы сверх 50.
Перестановка не распространяется на последний компонент. Допустимость иной очередности за пределами этой пары не исследуется. -/
def docketKey : String := "Недостаточная уплата по долгу с издержками и двумя видами процентов"

def inputs : List Input :=
  [hearing docketKey [25,2,0] 20 20 0,
   hearing docketKey [25,2,1] 20 20 0,
   hearing docketKey [25,0,0] 20 20 0,
   hearing docketKey [10,2,0] 20 20 0,
   hearing docketKey [51,2,0] 20 20 0,
   hearing docketKey [60,2,0] 20 20 0,
   hearing docketKey [9,2,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let firstMain := ev.history.2.getD 2 0
  let tx : PerformanceCosts.Transfer := ⟨cash,fee⟩
  let p := if on firstMain then Priority.mk .principal .costs .useInterest (by decide) else statutory
  let a := (Debt.mk 10 5 35 4).settle tx.receivedBySeller p
  let r := a.remaining
  one [r.costs,r.useInterest,r.principal,r.delayInterest,a.unapplied,tx.debited]

def separate (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let firstMain := ev.history.2.getD 2 0
  let m := if firstMain==1 then cash else cash-15
  let n := if firstMain==1 then cash-35 else cash
  one [10-n,5-(n-10),35-m,4-(cash-50),cash-54,cash+fee]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cash := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  match sheet with
  | [cost,use,mainDebt,delay,surplus,totalOut] =>
    cost+use+mainDebt+delay+cash==54+surplus && totalOut==cash+fee && delay≤4
  | _ => false

def trial : Trial := ⟨docketKey,inputs,6,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,25,4,0,27]],[[10,5,10,4,0,27]],[[0,0,25,4,0,25]],[[0,5,35,4,0,12]],[[0,0,0,3,0,53]],[[0,0,0,0,6,62]],[[1,5,35,4,0,11]]] := by
  rw [trial.replay checked]
  rfl
end P049

end Obligations.Audit.Trial272.Service
