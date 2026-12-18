import Audit.Trial272.Kernel
import Audit.AssumedActConsistency
import Audit.BookPledgedTests

namespace Obligations.Audit.Trial272.PledgeMove
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open DebtAssumption BookPledged

namespace P198
/- 4.14/1 · 245:11 · Obligations.Audit.AssumedActConsistency.act_result
Договор 1, долг 2 суммой 100, кредитор 5 и должники 6 и 7. В день 2 заключено соглашение с кредитором. Имущество 11 в залоге по инструменту 9, предел 70. · Акт, который вправе требовать кредитор
Сарбаш о сохранении прав. Нехватка доказательств исключения описана в исходной модели.
В дополнение к основному долгу существовала обязанность передать документ 81, срок 3. Оговорка об исключении акта с даты 2 становится известна 6. Ноль означает отсутствие исполнения.
Поля фактов · actN:исключённый акт;doneN:исполнение;cut:срез;seen:известно по
Поля ведомости · ask:1 требовать 2 пробел;debtor:с кого;claimant:в пользу;item:предмет
Исполнение на дату среза закрывает требование и делает пробел об исключении несущественным. Для неисполненного акта этот пробел значим.
Проверено одно дополнительное действие. Денежный долг не зависит от исполнения этого акта. -/
def docketKey : String := "Договор 1, долг 2 суммой 100, кредитор 5 и должники 6 и 7. В день 2 заключено соглашение с кредитором. Имущество 11 в залоге по инструменту 9, предел 70. · Акт, который вправе требовать кредитор"

def inputs : List Input :=
  [hearing docketKey [82,0] 4 6 0,
   hearing docketKey [81,0] 4 6 0,
   hearing docketKey [81,0] 4 5 0,
   hearing docketKey [82,0] 2 6 0,
   hearing docketKey [82,4] 4 6 0,
   hearing docketKey [82,5] 4 6 0,
   hearing docketKey [81,3] 4 5 0,
   hearing docketKey [82,0] 3 6 0]

def actual (ev : Input) : Outcomes :=
  let actN := ev.history.2.getD 0 0
  let doneN := ev.history.2.getD 1 0
  let f := BookInvoke.file 100 .release
  let rights : Rights Nat Nat := ⟨f.agreement.ref,[⟨.act actN,.contract,atDay 2,atDay 6⟩]⟩
  let side : SideDuty Nat Nat Nat := ⟨1,2,81,⟨6,5,.perform 81⟩,atDay 3,if doneN==0 then none else some (atDay doneN)⟩
  match f.incomingAct rights side ev.cut ev.knownThrough with
  | .ok (some ⟨a,b,.perform x⟩) => one [1,a,b,x]
  | .ok none => one [0,0,0,0]
  | .error .evidence => one [2,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let actN := ev.history.2.getD 0 0
  let doneN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  if cut<3 || (doneN>0 && doneN≤cut) then one [0,0,0,0]
  else if actN==81 then one [if seen<6 then 2 else 0,0,0,0] else one [1,7,5,81]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [ask,debtor,claimant,item] =>
    debtor==7*bit (ask==1) && claimant==5*bit (ask==1) && item==81*bit (ask==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,7,5,81]],[[0,0,0,0]],[[2,0,0,0]],[[0,0,0,0]],[[0,0,0,0]],[[1,7,5,81]],[[0,0,0,0]],[[1,7,5,81]]] := by
  rw [trial.replay checked]
  rfl
end P198

namespace P199
/- 4.14/2 · 245:39 · Obligations.Audit.BookPledged.status
Договор 1, долг 2 суммой 100, кредитор 5 и должники 6 и 7. В день 2 заключено соглашение с кредитором. Имущество 11 в залоге по инструменту 9, предел 70. · Залог третьего лица после смены должника
Сарбаш об обеспечении третьим лицом. Чистая выручка и старшинство в расчёте модели.
Залогодатель 10. Согласие при его наличии называет нового должника 7. По умолчанию сохраняется солидарность.
Поля фактов · released:освобождён прежний;yesN:согласие;value:выручка;senior:старшие
Поля ведомости · oldN:за 6;newN:за 7;limitN:обеспечено;recovery:из выручки
Обеспечение за двоих не удваивает предел. Без согласия залог сохраняется за оставшегося 6, после его освобождения прекращается.
При нулевой чистой выручке действительность залога и размер поступлений могут расходиться. -/
def docketKey : String := "Договор 1, долг 2 суммой 100, кредитор 5 и должники 6 и 7. В день 2 заключено соглашение с кредитором. Имущество 11 в залоге по инструменту 9, предел 70. · Залог третьего лица после смены должника"

def inputs : List Input :=
  [hearing docketKey [1,1,90,30] 4 4 0,
   hearing docketKey [1,0,90,30] 4 4 0,
   hearing docketKey [0,1,90,30] 4 4 0,
   hearing docketKey [0,0,90,30] 4 4 0,
   hearing docketKey [1,1,100,30] 4 4 0,
   hearing docketKey [1,1,90,90] 4 4 0,
   hearing docketKey [0,1,150,30] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let released := ev.history.2.getD 0 0
  let yesN := ev.history.2.getD 1 0
  let value := ev.history.2.getD 2 0
  let senior := ev.history.2.getD 3 0
  let cl : Clause := if on released then .release else .ordinary
  let approved := on yesN
  match cover cl approved,proceeds cl approved 100 70 value senior with
  | .ok c,.ok sum =>
    one [bit (c.status==.original || c.status==.both),bit (c.status==.incoming || c.status==.both),c.principal,sum]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let released := ev.history.2.getD 0 0
  let yesN := ev.history.2.getD 1 0
  let value := ev.history.2.getD 2 0
  let senior := ev.history.2.getD 3 0
  let capN := if released==1 && yesN==0 then 0 else 70
  one [1-released,yesN,capN,min capN (value-senior)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let value := ev.history.2.getD 2 0
  let senior := ev.history.2.getD 3 0
  match sheet with
  | [oldN,newN,limitN,recovery] =>
    recovery≤limitN && recovery≤value-senior && limitN≤70 && (oldN+newN>0)==(limitN>0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,70,60]],[[0,0,0,0]],[[1,1,70,60]],[[1,0,70,60]],[[0,1,70,70]],[[0,1,70,0]],[[1,1,70,70]]] := by
  rw [trial.replay checked]
  rfl
end P199

namespace P200
/- 4.14/3 · 246:39 · Obligations.Audit.BookPledged.property
Договор 1, долг 2 суммой 100, кредитор 5 и должники 6 и 7. В день 2 заключено соглашение с кредитором. Имущество 11 в залоге по инструменту 9, предел 70. · Переход заложенной вещи должника
Сарбаш о судьбе обеспечения имуществом прежнего должника. В модели важен собственник на момент перевода.
Поставщик залога 6 освобождён. Его имущество переходит к 7 отдельно. Дата подтверждения 5, согласие третьего лица отсутствует.
Поля фактов · asset:вещь;whenN:переход вещи;seen:известно по
Поля ведомости · status:1 за 7 2 прекращено 3 пробел;provider:залогодатель по делу;amount:обеспечено
Только переход вещи 11 не позднее перевода сохраняет обеспечение за 7. Поздняя выписка может устранить пробел без переноса даты.
Последующего восстановления прекратившегося залога из поздней передачи не выводим. -/
def docketKey : String := "Договор 1, долг 2 суммой 100, кредитор 5 и должники 6 и 7. В день 2 заключено соглашение с кредитором. Имущество 11 в залоге по инструменту 9, предел 70. · Переход заложенной вещи должника"

def inputs : List Input :=
  [hearing docketKey [11,2] 4 5 0,
   hearing docketKey [12,2] 4 5 0,
   hearing docketKey [11,3] 4 5 0,
   hearing docketKey [11,1] 4 5 0,
   hearing docketKey [11,2] 4 4 0,
   hearing docketKey [12,2] 4 4 0,
   hearing docketKey [11,3] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let asset := ev.history.2.getD 0 0
  let whenN := ev.history.2.getD 1 0
  let c := pledge 70 false
  let shift := AssetMove.mk c.ref asset 6 7 (atDay whenN) (atDay 5)
  match (BookInvoke.file 100 .release).securityAt {c with provider := 6,moves := [shift]} ev.cut ev.knownThrough with
  | .ok v => one [if v.status==.incoming then 1 else if v.status==.ended then 2 else 0,v.provider,v.principal]
  | .error .evidence => one [3,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let asset := ev.history.2.getD 0 0
  let whenN := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  if asset != 11 || whenN>2 then one [2,6,0] else if seen<5 then one [3,0,0] else one [1,7,70]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,provider,amount] =>
    amount==70*bit (status==1) && provider==7*bit (status==1)+6*bit (status==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,7,70]],[[2,6,0]],[[2,6,0]],[[1,7,70]],[[3,0,0]],[[2,6,0]],[[2,6,0]]] := by
  rw [trial.replay checked]
  rfl
end P200

end Obligations.Audit.Trial272.PledgeMove
