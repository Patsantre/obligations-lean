import Audit.Trial272.Kernel
import Audit.BookGuarantorLimit
import Audit.BookGuarantorLoss
import Audit.BookGuarantorPair
import Audit.BookGuarantorTests
import Audit.BookSecurityGapsCore

namespace Obligations.Audit.Trial272.SuretyScope
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Surety BookGuarantor

namespace P099
/- 3.8/1 · 141:24 · Obligations.Audit.BookSecurityGaps.compare
Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Солидарная и субсидиарная ответственность за долг 7
Сарбаш. Сопоставление двух режимов при одинаковом остатке, связанном с требованиями гл. 5.
Основной долг 70. Ответ 0 не обращались, 1 ожидается, 2 отказ, 3 истёк разумный срок. Доступная непосредственно часть определена без повторов. Иных условий нет.
Поля фактов · reply:ответ 0;direct:напрямую;paid:уже получено
Поля ведомости · solidary:по солидарному;subsidiary:по субсидиарному;same:совпали
Суммы совпадают после отказа или истечения срока при отсутствии прямого пути. При нулевом долге различие порядка не влияет.
Суммировать режимы нельзя. Проверка доступности прямого взыскания или зачёта самостоятельна. -/
def docketKey : String := "Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Солидарная и субсидиарная ответственность за долг 7"

def inputs : List Input :=
  [hearing docketKey [2,0,0] 20 20 0,
   hearing docketKey [1,0,0] 20 20 0,
   hearing docketKey [0,0,0] 20 20 0,
   hearing docketKey [3,0,0] 20 20 0,
   hearing docketKey [2,20,0] 20 20 0,
   hearing docketKey [2,70,0] 20 20 0,
   hearing docketKey [1,0,70] 20 20 0,
   hearing docketKey [2,20,30] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let reply := ev.history.2.getD 0 0
  let direct := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let f : DemandFacts := ⟨match reply with | 0 => .notRequested | 1 => .pending | 2 => .refused | _ => .reasonableTimeExpired,direct,false⟩
  let n := 70-paid
  let a := Surety.Route.solidary.available f n
  let b := Surety.Route.subsidiary.available f n
  one [a,b,bit (a==b)]

def separate (ev : Input) : Outcomes :=
  let reply := ev.history.2.getD 0 0
  let direct := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let n := 70-paid
  one [n,if reply<2 then 0 else n-direct,bit (n==0 || (reply≥2 && direct==0))]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 2 0
  match sheet with
  | [solidary,subsidiary,same] =>
    subsidiary ≤ solidary && solidary+paid==70 && same==bit (solidary==subsidiary)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[70,70,1]],[[70,0,0]],[[70,0,0]],[[70,70,1]],[[70,50,0]],[[70,0,0]],[[0,0,1]],[[40,20,0]]] := by
  rw [trial.replay checked]
  rfl
end P099

namespace P100
/- 3.8/2 · 142:36 · Obligations.Audit.BookGuarantor.one_limit
Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Единый лимит портфеля 7 и 8
Сарбаш, предельная сумма общего поручительства. Учитывается весь период действия по модели.
70 и 80, оба со сроком 2. Предел 90 на оба долга. Платёж по 7 под номером поручительства 100 либо за счёт самого должника. В расчёт предъявлены оба остатка.
Поля фактов · paid:по 7;under:под 100;whenPaid:день уплаты;cut:день
Поля ведомости · cap:свободный лимит;openAmt:остаток двух долгов;allowed:с поручителя;other:без покрытия
Любая полученная сумма уменьшает основной долг, но лишь платёж по этому поручительству уменьшает его предел. Будущее поступление не учтено.
Предполагается одно исполнение на известный долг. Распределение общего покрытия между долгами не закреплено. Пример несогласованного ручного среза сохранён отдельно. -/
def docketKey : String := "Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Единый лимит портфеля 7 и 8"

def inputs : List Input :=
  [hearing docketKey [30,1,4] 5 10 0,
   hearing docketKey [30,0,4] 5 10 0,
   hearing docketKey [30,1,6] 5 10 0,
   hearing docketKey [30,1,6] 6 10 0,
   hearing docketKey [0,1,4] 5 10 0,
   hearing docketKey [70,1,4] 5 10 0,
   hearing docketKey [70,0,4] 5 10 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let under := ev.history.2.getD 1 0
  let whenPaid := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let rs : List (Surety.Receipt Nat) := [⟨7,whenPaid,.principal,paid,if on under then some 100 else none⟩]
  let cap := (general.remainingLimit cut rs).getD 0
  let loan7 : Security.Installments Nat Nat := ⟨7,0,1,1,70,[⟨2,70⟩],rfl,[]⟩
  let loan8 : Security.Installments Nat Nat := ⟨8,0,1,1,80,[⟨2,80⟩],rfl,[]⟩
  let first := loanDebt loan7 .binding {} cut rs
  let second := loanDebt loan8 .binding {} cut rs
  let openAmt := first.overduePrincipal + second.overduePrincipal
  match general.amount cut [first,second] rs with
  | .ok n => one [cap,openAmt,n,openAmt-n]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let under := ev.history.2.getD 1 0
  let whenPaid := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seenPay := if cut<whenPaid then 0 else paid
  let u := 90-seenPay*under
  let g := 150-seenPay
  one [u,g,min u g,g-u]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [cap,openAmt,allowed,other] =>
    allowed+other==openAmt && allowed ≤ cap && cap ≤ 90 && (allowed==cap || allowed==openAmt)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[60,120,60,60]],[[90,120,90,30]],[[90,150,90,60]],[[60,120,60,60]],[[90,150,90,60]],[[20,80,20,60]],[[90,80,80,0]]] := by
  rw [trial.replay checked]
  rfl

theorem stale_input : general.amount 5 [oldDebt,newDebt] [⟨7,4,.principal,70,none⟩] = .ok 90 := rfl
end P100

namespace P101
/- 3.8/3 · 144:17 · Obligations.Audit.BookGuarantor.both
Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Кому причитается внутреннее возмещение между совместными поручителями 2 и 3
Сарбаш о совместном поручительстве. Итоговая внутренняя доля дана в реконструкции.
Особый долг 7 на 100. Основной должник заплатил 20. Поручители затем внесли 60 и до 20. Величина first — доля расхода, которую должен в итоге нести 2. Перечислено x в пользу 2. Иные платежи отсутствуют.
Поля фактов · last:платёж 3;quota:доля 2;x:возмещено 2
Поля ведомости · ready:внешний закрыт;valid:расчёт допустим;to2:оставшееся в пользу 2;to3:в пользу 3;external:внешний остаток
При равных долях из 80 расхода право 2 равно 20. Перевод 21 за пределом. Доля 65 меняет направление расчёта. До полного внешнего расчёта этот путь закрыт.
Недопустимое внутреннее перечисление отмечено как вход за пределами сверки. Вопрос иной компенсации не решён. -/
def docketKey : String := "Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Кому причитается внутреннее возмещение между совместными поручителями 2 и 3"

def inputs : List Input :=
  [hearing docketKey [20,40,10] 20 20 0,
   hearing docketKey [20,40,20] 20 20 0,
   hearing docketKey [20,40,21] 20 20 0,
   hearing docketKey [19,40,10] 20 20 0,
   hearing docketKey [20,40,0] 20 20 0,
   hearing docketKey [20,65,0] 20 20 0,
   hearing docketKey [20,60,0] 20 20 0]

def combined (last : Nat) : Shared 2 100 :=
  let s := JointAccount.start (JointCoverage.whole (n:=2) (face:=100))
  ((s.post (.debtor 0) 20).post (.surety 0) 60).post (.surety 1) last

def actual (ev : Input) : Outcomes :=
  let last := ev.history.2.getD 0 0
  let quota := ev.history.2.getD 1 0
  let x := ev.history.2.getD 2 0
  let a := combined last
  let yes := a.external.remaining == 0
  let valid := yes && quota ≤ a.outlay 0 + a.outlay 1 && x ≤ a.outlay 0 - quota
  let received := payment x 0 0 1
  one [bit yes,bit valid,if valid then a.outlay 0-quota-received else 0,if valid then quota-a.outlay 0 else 0,a.external.remaining]

def separate (ev : Input) : Outcomes :=
  let last := ev.history.2.getD 0 0
  let quota := ev.history.2.getD 1 0
  let x := ev.history.2.getD 2 0
  let eligible := last == 20 && (x==0 || x+quota ≤ 60)
  if eligible then one [1,1,60-(quota+x),quota-60,0] else one [bit (last==20),0,0,0,20-last]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [ready,valid,to2,to3,external] =>
    to2*to3==0 && valid≤ready && ready==bit (external==0) && (valid==1 || to2+to3==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,10,0,0]],[[1,1,0,0,0]],[[1,0,0,0,0]],[[0,0,0,0,1]],[[1,1,20,0,0]],[[1,1,0,5,0]],[[1,1,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem boundary (x y : Nat) : lePair (combined 20) x y 40 ↔ x ≤ 20 ∧ y = 0 :=
  equal_shares x y
end P101

namespace P102
/- 3.8/4 · 146:9 · Obligations.Audit.BookGuarantor.positive
Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Утрата кредитором залога по обеспеченному долгу 7
Сарбаш о защите рассчитывавшего на залог поручителя.
Доступно с поручителя 70. При заключении залог существовал, исходно 100 за вычетом 20 старшему. Текущая чистая выручка указана до тех же старших 20. Отдельные отказы от освобождения, квалификация гражданина и разумные ожидания заданы.
Поля фактов · now:выручка;fault:причина на 1;rely:разумное ожидание;citizen:гражданин;waive:отказ
Поля ведомости · released:освобождение;payable:доступно;principal:долг 0
Освобождение ограничено реальной потерей в покрываемых 70. Для гражданина отказ не снимает защиту. Отсутствие причинения или разумного ожидания даёт ноль.
Стоимость залога, старшинство и причинность доказаны вне модели. Непокрытый остаток заёмщика не прощается. -/
def docketKey : String := "Должник 0, кредитор 1 и поручитель 2. Требования по 7 и 8 не смешиваются, кроме проверки общего лимита по поручительству с номером 100 · Утрата кредитором залога по обеспеченному долгу 7"

def inputs : List Input :=
  [hearing docketKey [50,1,1,1,1] 20 20 0,
   hearing docketKey [50,0,1,1,1] 20 20 0,
   hearing docketKey [50,1,0,1,1] 20 20 0,
   hearing docketKey [50,1,1,0,1] 20 20 0,
   hearing docketKey [50,1,1,0,0] 20 20 0,
   hearing docketKey [90,1,1,1,1] 20 20 0,
   hearing docketKey [20,1,1,1,1] 20 20 0,
   hearing docketKey [50,1,1,1,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let now := ev.history.2.getD 0 0
  let fault := ev.history.2.getD 1 0
  let rely := ev.history.2.getD 2 0
  let citizen := ev.history.2.getD 3 0
  let waive := ev.history.2.getD 4 0
  let e : Impairment := ⟨⟨100,20⟩,⟨now,20⟩,true,on fault,on rely,on waive⟩
  let t := {general with citizen := on citizen}
  match t.amount ev.cut.day [oldDebt] [] (some (7,e)) with
  | .ok n => one [e.release t.citizen 70,n,70]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let now := ev.history.2.getD 0 0
  let fault := ev.history.2.getD 1 0
  let rely := ev.history.2.getD 2 0
  let citizen := ev.history.2.getD 3 0
  let waive := ev.history.2.getD 4 0
  let loss := if fault*rely==1 && (citizen==1 || waive==0) then min 70 (90-now) else 0
  one [loss,70-loss,70]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [released,payable,principal] =>
    released+payable==principal && principal==70
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[40,30,70]],[[0,70,70]],[[0,70,70]],[[0,70,70]],[[40,30,70]],[[0,70,70]],[[70,0,70]],[[40,30,70]]] := by
  rw [trial.replay checked]
  rfl
end P102

end Obligations.Audit.Trial272.SuretyScope
