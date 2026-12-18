import Audit.Trial272.Kernel
import Audit.ForgivenessConsentConsistency
import Obligations.Forgiveness
import Obligations.ForgivenessExamples

namespace Obligations.Audit.Trial272.Waiver
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Discharge Forgiveness
open ClaimTransfer.Statutory (Evidence)
def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)
def price : Key String := ⟨"поставка","цена","покупатель","поставщик"⟩
def fine : Key String := {price with duty := "штраф"}
def interest : Key String := {price with duty := "проценты за пользование"}
def costs : Key String := {price with duty := "издержки"}
def other : Key String := {price with contract := "другая поставка"}
def duty (k : Key String) (qty : Nat) (payments : List Delay.Entry := []) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t 21)
  ⟨{schedule := ⟨ref,t 1,qty,[⟨t 21,qty⟩],payments,t 40⟩},true⟩
def base : Book String String := {duties := [duty price 100000,duty fine 12000,duty other 25000]}
def notice : Notice String := {
  sent := t 8,delivery := .received 10,order := 5,receivedAsStated := yes,
  replyUntil := t 15 24,checkedThrough := t 40}
def release : Release String := {
  id := "освобождение по поставке",main := price,accessories := [fine],formation := .byNotice notice,
  creditorAssented := yes,otherwiseValid := yes,thirdPartyRightsIntact := yes,
  donativeIntent := no,giftPermitted := no}
def objection (day : Nat) : Objection String :=
  ⟨release.id,price.debtor,price.creditor,t day 7,.decided true (t day 7)⟩
def withNotice (n : Notice String) := {release with formation := .byNotice n}
def readAt (a : Release String) (b : Book String String) (cut seen : Surety.Moment) := do
  let r ← a.apply b cut seen
  let principal ← r.book.remaining price cut seen
  let penalty ← r.book.remaining fine cut seen
  return (r.status,r.effective,principal,penalty)

namespace P263
/- 6.9/1 · 325:20 · Obligations.Forgiveness.infringedRightsPreventRelease
Освобождение покупателя при затронутых правах третьего лица
Сарбаш о запрете нарушения прав. Два дополнения при неизвестности построены отдельно.
По поставке цена 100000, начислено 12000. Уведомление получено 10-го. Проверка по окончании срока возражений, при отсутствии намерения одарить.
Поля фактов · intact:права сохранены или 2 неизвестно;valid:действительно по другим условиям
Поля ведомости · openN:нужен факт;doneN:прощено;priceN:цена;fineN:штраф;outN:иная поставка
Нарушение прав сохраняет долг и штраф. При независимом препятствии пробел по третьему лицу исход не меняет. Другая поставка всегда сохраняется.
Происхождение прав третьего лица и правомерность дарения не устанавливаются. 2 в исходных данных означает отсутствие сведений. -/
def docketKey : String := "Освобождение покупателя при затронутых правах третьего лица"

def inputs : List Input :=
  [hearing docketKey [0,1] 20 20 0,
   hearing docketKey [1,1] 20 20 0,
   hearing docketKey [2,1] 20 20 0,
   hearing docketKey [1,0] 20 20 0,
   hearing docketKey [2,0] 20 20 0,
   hearing docketKey [0,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let intact := ev.history.2.getD 0 0
  let valid := ev.history.2.getD 1 0
  let runDoc := fun (e : Evidence) =>
    let doc := {release with otherwiseValid := if on valid then yes else no,thirdPartyRightsIntact := if intact==2 then e else if on intact then yes else no}
    do
      let r ← doc.apply base (t 20) (t 20)
      let unpaid := fun k => r.book.remaining k (t 20) (t 20)
      return [bit (r.status == Forgiveness.Status.confirmed),← unpaid price,← unpaid fine,← unpaid other]
  match runDoc .pending with
  | .ok row => one (0::row)
  | .error (.factNeeded _) =>
    match runDoc no,runDoc yes with
    | .ok x,.ok y => [1::x,1::y]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let intact := ev.history.2.getD 0 0
  let valid := ev.history.2.getD 1 0
  let x := [0,100000,12000,25000]
  let y := [1,0,0,25000]
  if intact*valid==0 then one (0::x) else if intact==1 then one (0::y) else [1::x,1::y]

def balance (ev : Input) (sheet : Record) : Bool :=
  let intact := ev.history.2.getD 0 0
  match sheet with
  | [openN,doneN,priceN,fineN,outN] =>
    priceN+fineN+112000*doneN==112000 && outN==25000 && (openN==0 || intact==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,100000,12000,25000]],[[0,1,0,0,25000]],[[1,0,100000,12000,25000],[1,1,0,0,25000]],[[0,0,100000,12000,25000]],[[0,0,100000,12000,25000]],[[0,0,100000,12000,25000]]] := by
  rw [trial.replay checked]
  rfl

theorem noPermission (x : Release String) (asOf : Moment)
    (h : x.thirdPartyRightsIntact.atTime asOf = some false) : x.permitted asOf = some false :=
  infringedRightsPreventRelease x asOf h
end P263

namespace P264
/- 6.9/2 · 326:22 · Obligations.Audit.ForgivenessConsentConsistency.reevaluation
Повторное рассмотрение одного уведомления после возражения
Сарбаш о несогласии должника. Срок и момент доставки заданы для эксперимента.
Оцениваем тот же долг при получении в момент 10/5. Возражение отправляется в порядке 7. Первое прочтение по данным дня 11. Срок ответа до 15/24.
Поля фактов · dayN:возражение или 0;rightN:верный адресат;seen:известно до конца дня
Поля ведомости · flagN:1 презумпция 2 подтверждено 3 возражение;whenN:день эффекта или 0;priceN:цена;fineN:штраф;earlyN:ранняя цена;again:цена при пересмотре;againFine:штраф при пересмотре
Книга раннего решения и пересчёт с нуля дают одинаковый статус, дату и обе суммы. Возражение в срок снимает презумпцию. Молчание, пропуск срока и письмо иному лицу сохраняют освобождение.
Сведение о своевременном возражении доступно с заданной даты отправки. Отдельный спор о доставке здесь не моделируется. -/
def docketKey : String := "Повторное рассмотрение одного уведомления после возражения"

def inputs : List Input :=
  [hearing docketKey [13,1] 10 14 0,
   hearing docketKey [13,1] 10 12 0,
   hearing docketKey [13,1] 10 13 0,
   hearing docketKey [13,1] 10 20 0,
   hearing docketKey [13,0] 10 20 0,
   hearing docketKey [15,1] 10 20 0,
   hearing docketKey [16,1] 10 20 0,
   hearing docketKey [0,1] 10 20 0,
   hearing docketKey [0,1] 10 15 0,
   hearing docketKey [0,1] 10 14 0]

def actual (ev : Input) : Outcomes :=
  let dayN := ev.history.2.getD 0 0
  let rightN := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  let msg := {objection dayN with addressedTo := if on rightN then price.creditor else "посторонний"}
  let doc := withNotice {notice with objections := if dayN == 0 then [] else [msg]}
  let view := fun b => readAt doc b (t 10 5) (t seen 24)
  match doc.apply base (t 10 5) (t 11) with
  | .error _ => []
  | .ok early =>
    match view base,view early.book,early.book.remaining price (t 10 5) (t 11) with
    | .ok (s,v,x,y),.ok (s',v',p,q),.ok z =>
      let codeN := if s == .presumed then 1 else if s == .confirmed then 2 else if s == .objected then 3 else 0
      if s == s' && v == v' then one [codeN,(v.map (·.day)).getD 0,x,y,z,p,q] else []
    | _,_,_ => []

def separate (ev : Input) : Outcomes :=
  let dayN := ev.history.2.getD 0 0
  let rightN := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  if dayN>0 && dayN<=min 15 seen && rightN==1 then one [3,0,100000,12000,0,100000,12000] else
  one [if seen>=15 then 2 else 1,10,0,0,0,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [flagN,whenN,priceN,fineN,earlyN,again,againFine] =>
    priceN==again && againFine==fineN && earlyN==0 && priceN+fineN+11200*whenN==112000 && (flagN==3)==(whenN==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,7,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,0,100000,12000,0,100000,12000]],[[1,10,0,0,0,0,0]],[[3,0,100000,12000,0,100000,12000]],[[3,0,100000,12000,0,100000,12000]],[[2,10,0,0,0,0,0]],[[3,0,100000,12000,0,100000,12000]],[[2,10,0,0,0,0,0]],[[2,10,0,0,0,0,0]],[[2,10,0,0,0,0,0]],[[1,10,0,0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P264

end Obligations.Audit.Trial272.Waiver
