import Audit.Trial272.Kernel
import Audit.BookMortalTests
import Audit.BookWindupTests

namespace Obligations.Audit.Trial272.RemainingPart
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Discharge
open ClaimTransfer.Statutory (Evidence)
def t (n : Nat) : Moment := ⟨n,0⟩
def givenAt (v : Nat) (day := 1) : Evidence := if v==2 then .pending else .decided (on v) (t day)
def contract : Target String String := ⟨"подряд","оформление залов","исполнитель","заказчик"⟩
def ledger : Book String String :=
  let ref := Damages.Ref.mk contract.contract contract.duty "просрочка" contract.debtor contract.creditor (t 9)
  {duties := [⟨{schedule := ⟨ref,t 1,10,[⟨t 9,10⟩],[⟨t 6,2⟩],t 30⟩},true⟩]}
def endEvent (x : String) : Death.Event String := ⟨"смерть",x,t 12,givenAt 1 14⟩
def disposition (e : Death.Event String) (side : Death.Side) (u v : Evidence) (cut seen : Nat) : List Nat :=
  let bond : Death.Bond String := ⟨contract,side,u,v⟩
  match e.status bond (t cut) (t seen) with
  | .error (.factNeeded _) => [3,0,0,0]
  | .error _ => []
  | .ok .passes =>
    match e.opening bond side ledger (t cut) (t seen) with
    | .ok n => [2,0,0,n]
    | _ => []
  | .ok s =>
    match e.personalBook bond ledger (t cut) (t seen) with
    | .ok h =>
      match h.remaining contract (t cut) (t seen) with
      | .ok q => [bit (s == .personallyEnded),q,8-q,0]
      | _ => []
    | _ => []

namespace P270
/- 6.12/1 · 333:5 · Obligations.Audit.BookMortal.dual
Смерть исполнителя и оставшиеся восемь залов
Сарбаш о двух основаниях личного характера. Реконструкция применимости к оформлению залов.
До смерти исполнено 2 из 10. Смерть в день 12 доказана 14-го. По каждому основанию 2 означает неизвестность. При пробеле числовые поля не определены и замещены нулём.
Поля фактов · needs:личное участие;tied:иначе неразрывно;cut:день;seen:известно
Поля ведомости · stateN:0 прежнее 1 прекращено 2 переходит 3 не установлено;priorN:прежний остаток;deadN:прекращено;estate:подлежит переходу
Личного участия либо иной неразрывной связи достаточно для прекращения восьми единиц. Два исключённых основания открывают переход. Пробел важен лишь при отсутствии достаточного основания или доказательства смерти.
Размер наследственной массы и выбор преемников вне проверки. Код 3 означает отсутствие решения по остатку. -/
def docketKey : String := "Смерть исполнителя и оставшиеся восемь залов"

def inputs : List Input :=
  [hearing docketKey [1,0] 12 14 0,
   hearing docketKey [0,0] 12 14 0,
   hearing docketKey [0,1] 12 14 0,
   hearing docketKey [0,2] 12 14 0,
   hearing docketKey [1,2] 12 14 0,
   hearing docketKey [2,1] 12 14 0,
   hearing docketKey [1,0] 12 13 0,
   hearing docketKey [1,0] 11 14 0,
   hearing docketKey [2,0] 12 14 0]

def actual (ev : Input) : Outcomes :=
  let needs := ev.history.2.getD 0 0
  let tied := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  one (disposition (endEvent contract.debtor) .debtor (givenAt needs) (givenAt tied) cut seen)

def separate (ev : Input) : Outcomes :=
  let needs := ev.history.2.getD 0 0
  let tied := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let n := 10-2
  if cut<12 then one [0,n,0,0] else
  if seen<14 then one [3,0,0,0] else
  if needs==1 || tied==1 then one [1,0,n,0] else
  if needs+tied==0 then one [2,0,0,n] else one [3,0,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [stateN,priorN,deadN,estate] =>
    priorN+deadN+estate+8*bit (stateN==3)==8 && (estate>0)==(stateN==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,8,0]],[[2,0,0,8]],[[1,0,8,0]],[[3,0,0,0]],[[1,0,8,0]],[[1,0,8,0]],[[3,0,0,0]],[[0,8,0,0]],[[3,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P270

namespace P271
/- 6.12/2 · 333:34 · Obligations.Audit.BookMortal.flip
Одинаковые признаки у исполнителя и заказчика
Сарбаш о симметрии оснований, сопоставление ролей по одному договору.
Два из десяти залов сданы. Меняется только личность умершего либо одно из свойств предоставления. Обрабатываем отдельно каждую роль того же договора.
Поля фактов · whoN:1 исполнитель 0 заказчик 2 посторонний;required:предоставление личное;linked:иная связь
Поля ведомости · debN:статус должника;credN:статус кредитора;endsN:прекращено;passed:переходит;orig:оба прежних
Основание действует симметрично, адрес переходит на соответствующую сторону. Статус 1 означает прекращение, 2 переход, 0 отсутствие эффекта для роли. Две проекции не удваивают долг.
В каждом профиле одно событие смерти. Характер личной связи задан по обеим сторонам для сравнения. -/
def docketKey : String := "Одинаковые признаки у исполнителя и заказчика"

def inputs : List Input :=
  [hearing docketKey [1,1,0] 12 14 0,
   hearing docketKey [0,1,0] 12 14 0,
   hearing docketKey [2,1,0] 12 14 0,
   hearing docketKey [1,0,0] 12 14 0,
   hearing docketKey [0,0,0] 12 14 0,
   hearing docketKey [1,0,1] 12 14 0,
   hearing docketKey [0,0,1] 12 14 0]

def actual (ev : Input) : Outcomes :=
  let whoN := ev.history.2.getD 0 0
  let required := ev.history.2.getD 1 0
  let linked := ev.history.2.getD 2 0
  let person := if whoN==1 then contract.debtor else if whoN==0 then contract.creditor else "гость"
  let view := fun side => disposition (endEvent person) side (givenAt required) (givenAt linked) 12 14
  match view .debtor,view .creditor with
  | [a,d,x,y],[c,f,z,w] => one [a,c,x+z,y+w,min d f]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let whoN := ev.history.2.getD 0 0
  let required := ev.history.2.getD 1 0
  let linked := ev.history.2.getD 2 0
  let pers := decide (required+linked>0)
  let statusN := if pers then 1 else 2
  if whoN==2 then one [0,0,0,0,8] else one [whoN*statusN,(1-whoN)*statusN,8*bit pers,8*bit (!pers),0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let whoN := ev.history.2.getD 0 0
  match sheet with
  | [debN,credN,endsN,passed,orig] =>
    debN*credN==0 && endsN+passed+orig==8 && orig==8*bit (whoN==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,8,0,0]],[[0,1,8,0,0]],[[0,0,0,0,8]],[[2,0,0,8,0]],[[0,2,0,8,0]],[[1,0,8,0,0]],[[0,1,8,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P271

namespace P272
/- 6.13/§ · 334:14 · Obligations.Audit.BookWindup.shared
Организация-подрядчик и запись в реестре
Сарбаш о ликвидации. Для исключения отдельно проверяется условие общего последствия в проекте.
Оформлены 2 из 10 залов. Запись в день 12, доказательство 14-го. Обычный долг без специального плательщика проверяется после установления статуса организации. Значение 2 — неизвестность для признака.
Поля фактов · kindN:0 ликвидация 1 исключение 2 начало ликвидации 3 реорганизация;ordinary:общий режим;existsN:факт записи;noOther:нет специального плательщика;seen:известно
Поля ведомости · flagN:0 сохраняется 1 прекращено 2 требуются сведения 3 особое правило;qty:остаток определённый;cancelled:прекращено определённо
Ликвидация и обычное исключение снимают 8. Лишь второе зависит от признака общего режима. Начало процедуры и реорганизация эту запись о прекращении не создают.
При кодах 2 и 3 оба числа неприменимы. Вопрос специального преемства не разрешён. Реорганизация проверена только на данное основание прекращения. -/
def docketKey : String := "Организация-подрядчик и запись в реестре"

def inputs : List Input :=
  [hearing docketKey [0,1,1,1] 12 14 0,
   hearing docketKey [1,1,1,1] 12 14 0,
   hearing docketKey [1,0,1,1] 12 14 0,
   hearing docketKey [1,2,1,1] 12 14 0,
   hearing docketKey [0,2,1,1] 12 14 0,
   hearing docketKey [2,1,1,1] 12 14 0,
   hearing docketKey [3,1,1,1] 12 14 0,
   hearing docketKey [1,1,0,1] 12 14 0,
   hearing docketKey [0,1,0,1] 12 14 0,
   hearing docketKey [0,1,1,0] 12 14 0,
   hearing docketKey [1,1,1,1] 12 13 0,
   hearing docketKey [0,1,1,1] 12 13 0]

def actual (ev : Input) : Outcomes :=
  let kindN := ev.history.2.getD 0 0
  let ordinary := ev.history.2.getD 1 0
  let existsN := ev.history.2.getD 2 0
  let noOther := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  let k : Liquidation.RegistryKind := match kindN with
    | 0 => .liquidation
    | 1 => .inactiveExclusion
    | 2 => .windingUp
    | _ => .reorganization
  let entry : Liquidation.Registry String := ⟨contract.debtor,"регистрация",t 12,k,givenAt existsN 14,givenAt ordinary⟩
  match entry.ordinaryDebt contract ledger (givenAt noOther) (t 12) (t seen) with
  | .ok h =>
    match h.remaining contract (t 12) (t seen) with
    | .ok n => one [bit (n==0),n,8-n]
    | _ => []
  | .error (.evidence _) => one [2,0,0]
  | .error .specialRule => one [3,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let kindN := ev.history.2.getD 0 0
  let ordinary := ev.history.2.getD 1 0
  let existsN := ev.history.2.getD 2 0
  let noOther := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  if kindN>=2 then one [0,8,0] else
  if seen<14 then one [2,0,0] else
  if existsN==0 then one [0,8,0] else
  if kindN*ordinary==2 then one [2,0,0] else
  if (kindN==1 && ordinary==0) || noOther==0 then one [3,0,0] else one [1,0,10-2]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [flagN,qty,cancelled] =>
    qty+cancelled==8*bit (flagN<2) && cancelled==8*bit (flagN==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,8]],[[1,0,8]],[[3,0,0]],[[2,0,0]],[[1,0,8]],[[0,8,0]],[[0,8,0]],[[0,8,0]],[[0,8,0]],[[3,0,0]],[[2,0,0]],[[2,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P272

end Obligations.Audit.Trial272.RemainingPart
