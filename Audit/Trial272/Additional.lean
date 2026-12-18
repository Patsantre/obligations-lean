import Audit.Trial272.Kernel
import Audit.BookPointLossBack
import Audit.BookSecondaryTests
import Audit.SubsidiaryBalanceConsistency

namespace Obligations.Audit.Trial272.Additional
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Subsidiary BookPointLoss
def statement (c : Subsidiary.Case Nat Nat) (day endN : Nat) :=
  match c.position (date day) (date endN),c.duties (date day) (date endN) (fun _ n => n) with
  | .ok v,.ok (_,d) => one [v.primary,v.opened,v.direct,v.againstAdditional,bit (d.any fun (r : Obligation Nat Nat) => r.debtor==3 && r.creditor==1)]
  | _,_ => []

namespace P226
/- 5.8/1 · 279:15 · Obligations.Audit.SubsidiaryBalanceConsistency.position_result
Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Доля основного долга, доступная к взысканию с дополнительного лица
Сарбаш об общем порядке. Прямая доступность и специальный предел недостаточности заданы раздельно.
Ответ по требованию охватывает часть суммы. Безакцептный способ прямого получения доступен с 11. Для установленного особого предела известна недостаточность 25.
Поля фактов · n:отказ в части;x:доступно напрямую;special:дополнительный предел;cut:срез
Поля ведомости · principal:основной долг;callN:открыто;directN:прямое погашение доступно;due:к лицу 3;has:есть требование 1 к 3
По отказу на 80 и доступности 30 требование к дополнительному лицу составляет 50, с пределом 25. До отказа оно не открыто.
Доступность средств ещё не является их фактическим поступлением и не уменьшает 100 в журнале основного долга. -/
def docketKey : String := "Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Доля основного долга, доступная к взысканию с дополнительного лица"

def inputs : List Input :=
  [hearing docketKey [80,30,0] 12 31 0,
   hearing docketKey [80,30,0] 11 31 0,
   hearing docketKey [80,30,1] 12 31 0,
   hearing docketKey [80,80,0] 12 31 0,
   hearing docketKey [100,30,0] 12 31 0,
   hearing docketKey [80,0,0] 12 31 0,
   hearing docketKey [80,90,0] 12 31 0]

def actual (ev : Input) : Outcomes :=
  let n := ev.history.2.getD 0 0
  let x := ev.history.2.getD 1 0
  let special := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let c := supply false
  let a : Access Nat Nat := ⟨key,88,date 11,date 23,date 11,.account 6 x x yes⟩
  let proc := if on special then Procedure.shortfall (Finding.mk 9 (date 12) (date 17) yes 25) else .common
  statement {c with answers := c.answers.map fun z => {z with portion := ⟨0,n⟩},access := [a],procedure := proc} cut 31

def separate (ev : Input) : Outcomes :=
  let n := ev.history.2.getD 0 0
  let x := ev.history.2.getD 1 0
  let special := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let opened := if cut≥12 then n else 0
  let u := min (opened-x) (if special==1 then 25 else 100)
  one [100,opened,min x opened,u,bit (u>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let special := ev.history.2.getD 2 0
  match sheet with
  | [principal,callN,directN,due,has] =>
    directN+due≤callN && callN≤principal && (has==1)==(due>0) && (special==0 || due≤25)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[100,80,30,50,1]],[[100,0,0,0,0]],[[100,80,30,25,1]],[[100,80,80,0,0]],[[100,100,30,70,1]],[[100,80,0,80,1]],[[100,80,80,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P226

namespace P227
/- 5.8/2 · 280:31 · Obligations.Audit.BookSecondary.overlap
Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Пересекающиеся источники удовлетворения
Сарбаш об исключении прямого удовлетворения. Пределы при неизвестной общей части реконструированы.
Долг 300000 по примеру SecurityExamples.loan. После отказа основного должника два инструмента обеспечивают доступ к счетам 1 и 2. Общий источник даёт вложенные пределы.
Поля фактов · a:первый;b:второй;shared:один пул
Поля ведомости · minN:без пересечения;maxN:максимум при вложении;due:при данном факте;directN:учтено
Неучёт пересечения двух сумм 30000 и 50000 занижает остаток на 30000. Если один источник закрывает долг целиком, итог сохраняется.
Промежуточное пересечение описано теоремой о диапазоне. Исполнительный расчёт показан для двух крайних вариантов. -/
def docketKey : String := "Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Пересекающиеся источники удовлетворения"

def inputs : List Input :=
  [hearing docketKey [30000,50000,1] 12 31 0,
   hearing docketKey [30000,50000,0] 12 31 0,
   hearing docketKey [50000,50000,1] 12 31 0,
   hearing docketKey [0,50000,1] 12 31 0,
   hearing docketKey [30000,300000,1] 12 31 0,
   hearing docketKey [30000,300000,0] 12 31 0,
   hearing docketKey [30000,280000,1] 12 31 0]

def actual (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let shared := ev.history.2.getD 2 0
  let c := BookSecondary.file a b (on shared)
  match c.position ⟨12,24⟩ (atDay 31) with
  | .ok v => one [BookSecondary.remainder v.primary a b 0,BookSecondary.remainder v.primary a b (min a b),v.againstAdditional,v.direct]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let shared := ev.history.2.getD 2 0
  let greatest := max a b
  let cash := if shared==1 then greatest else a+b
  one [300000-(a+b),300000-greatest,300000-cash,min 300000 cash]

def balance (ev : Input) (sheet : Record) : Bool :=
  let shared := ev.history.2.getD 2 0
  match sheet with
  | [minN,maxN,due,directN] =>
    minN≤due && due≤maxN && due+directN==300000 && due==(if shared==1 then maxN else minN)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[220000,250000,250000,50000]],[[220000,250000,220000,80000]],[[200000,250000,250000,50000]],[[250000,250000,250000,50000]],[[0,0,0,300000]],[[0,0,0,300000]],[[0,20000,20000,280000]]] := by
  rw [trial.replay checked]
  rfl

theorem range (a b left : Nat) :
    (∃ o, o ≤ min a b ∧ BookSecondary.remainder 300000 a b o = left) ↔
      300000-(a+b) ≤ left ∧ left ≤ 300000-max a b := BookSecondary.overlap 300000 a b left
end P227

namespace P228
/- 5.8/3 · 281:29 · Obligations.Audit.BookPointLoss.notice
Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Предупреждение и возражения против регресса
Сарбаш о предупреждении. Денежные интервалы и момент платежа в модели.
Лицо 3 привлечено требованием 3 дня 13 и заплатило 100 кредитору в день 18. Против основного требования есть возражение по последним 30 единицам. Самостоятельное основание регресса установлено.
Поля фактов · notice:день предупреждения 0 нет;toN:получатель;beginN:начало возражения
Поля ведомости · paidN:уплачено;exposed:открыто возражениям;defence:зачтено защиты;due:регресс
Сообщение должнику между обращением и оплатой защищает регресс 100. В момент платежа оно уже не даёт этой защиты.
В этом деле нет иска кредитора и самостоятельного вопроса о привлечении должника к процессу. -/
def docketKey : String := "Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Предупреждение и возражения против регресса"

def inputs : List Input :=
  [hearing docketKey [14,2,70] 22 30 0,
   hearing docketKey [0,2,70] 22 30 0,
   hearing docketKey [18,2,70] 22 30 0,
   hearing docketKey [17,2,70] 22 30 0,
   hearing docketKey [12,2,70] 22 30 0,
   hearing docketKey [14,9,70] 22 30 0,
   hearing docketKey [0,2,50] 22 30 0,
   hearing docketKey [14,2,50] 22 30 0]

def actual (ev : Input) : Outcomes :=
  let notice := ev.history.2.getD 0 0
  let toN := ev.history.2.getD 1 0
  let beginN := ev.history.2.getD 2 0
  let warnings : List (Warning Nat Nat) := if notice==0 then [] else [⟨key,3,3,toN,date notice,yes⟩]
  let f : InternalFile Nat Nat := {completeThrough := date 31,calls := [⟨key,3,1,3,date 13,date 13,100,yes⟩],objections := [⟨key,8,2,3,date 10,date 20,yes,⟨beginN,100⟩⟩],warnings}
  match (supply true).internal f (.regress (.contract 91) yes) (date 22) (date 30) with
  | .ok p => one [p.paid,p.openToObjections,p.establishedDefences,p.due]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let notice := ev.history.2.getD 0 0
  let toN := ev.history.2.getD 1 0
  let beginN := ev.history.2.getD 2 0
  if notice≥13 && notice<18 && toN==2 then one [100,0,0,100] else one [100,100,100-beginN,beginN]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [paidN,exposed,defence,due] =>
    defence≤exposed && exposed≤paidN && defence+due==paidN
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[100,0,0,100]],[[100,100,30,70]],[[100,100,30,70]],[[100,0,0,100]],[[100,100,30,70]],[[100,100,30,70]],[[100,100,50,50]],[[100,0,0,100]]] := by
  rw [trial.replay checked]
  rfl
end P228

namespace P229
/- 5.8/4 · 283:5 · Obligations.Audit.BookPointLoss.independent
Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Специальный порядок без предварительного требования
Сарбаш о специальных основаниях. Предполагается существование применимого правила в избранном варианте.
Нет обращения к основному должнику и ответа. Сведения об обстоятельстве 9, заменяющем общее условие, относятся к периоду 12–17. По общему порядку положительного основания нет.
Поля фактов · special:особый порядок;quantity:сумма в заключении;cut:срез;provedN:доказано
Поля ведомости · principal:основной долг;opened:открыто;directN:учтено прямо;due:дополнительное;claim:есть требование
Особый порядок открывает 70 и без требования, однако не позволяет взыскать 130 при долге 100. Общее правило даёт ноль.
По истечении подтверждённого периода потребовалось бы новое доказательство. -/
def docketKey : String := "Продажа за 100, право 47, основание 72, кредитор 1, основной должник 2, дополнительный 3. Срок 10, требование к 2 в день 11, отказ 12. Тест пересечения источников использует отдельный кредит. · Специальный порядок без предварительного требования"

def inputs : List Input :=
  [hearing docketKey [1,70,1] 12 31 0,
   hearing docketKey [0,70,1] 12 31 0,
   hearing docketKey [1,70,1] 11 31 0,
   hearing docketKey [1,70,0] 12 31 0,
   hearing docketKey [1,130,1] 12 31 0,
   hearing docketKey [1,0,1] 12 31 0,
   hearing docketKey [1,70,1] 17 31 0]

def actual (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let quantity := ev.history.2.getD 1 0
  let provedN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let v := Finding.mk 9 (date 12) (date 17) (if on provedN then yes else no) quantity
  let c := {supply false with calls := [],answers := [],procedure := if on special then .replaces v else .common}
  statement c cut 31

def separate (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let quantity := ev.history.2.getD 1 0
  let provedN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let n := if cut≥12 then special*provedN*min quantity 100 else 0
  one [100,n,0,n,bit (n>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let quantity := ev.history.2.getD 1 0
  match sheet with
  | [principal,opened,directN,due,claim] =>
    due==opened && directN==0 && due≤principal && due≤quantity && (due>0)==(claim==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[100,70,0,70,1]],[[100,0,0,0,0]],[[100,0,0,0,0]],[[100,0,0,0,0]],[[100,100,0,100,1]],[[100,0,0,0,0]],[[100,70,0,70,1]]] := by
  rw [trial.replay checked]
  rfl
end P229

end Obligations.Audit.Trial272.Additional
