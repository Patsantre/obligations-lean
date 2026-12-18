import Audit.Trial272.Kernel
import Audit.BookExtentsTests
import Audit.BookPointLossEnd
import Obligations.DischargeExamples

namespace Obligations.Audit.Trial272.EndBook
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
def t (d : Nat) (order := 0) : Moment := ⟨d,order⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)
def sale : Sale String String := ⟨"поставщик","покупатель","станок № 8",120000⟩
def deed := "продажа станка"
def wireDebt : Security.Installments String String :=
  ⟨"цена",sale.buyer,sale.seller,1,sale.price,[⟨10,sale.price⟩],by decide,[⟨15,30000⟩]⟩
def price : Duty String String := ⟨{schedule := Delay.Schedule.ofInstallments deed "просрочка цены" wireDebt 11 (t 40)},true⟩
def delivery : Duty String String := ⟨{
  schedule := Delay.Schedule.ofDatedDuty deed "передача" "просрочка передачи" ⟨sale.delivery,10,.pending⟩ (t 1) (t 40)},false⟩
def pay := price.target
def give := delivery.target
def emptyBook : Book String String := {duties := [delivery,price]}
def terms : Pact String String := {
  id := "соглашение сторон",left := sale.seller,right := sale.buyer,effective := t 12,leftAssented := yes,rightAssented := yes,
  lawful := yes,consistentWithNature := yes,legs := [⟨give,.whole,none⟩,⟨pay,.part ⟨0,40000⟩,none⟩]}
def agreement (p := terms) := {emptyBook with pacts := [p]}
def balances (b : Book String String) (d : Nat) := do
  return (← b.remaining give (t d 24) (t 30), ← b.remaining pay (t d 24) (t 30))
def result : Consequence String String String :=
  ⟨terms.id,t 18,yes,yes,⟨sale.buyer,sale.seller,.perform "вернуть полученные чертежи"⟩⟩
def right : UnilateralExercise.Agreement String String := {
  reference := deed,actor := sale.buyer,addressee := sale.seller,business := .both,
  grant := fun _ => {clause := true,noticeDays := 2}}
def original : Instrument String String := ⟨pay,"долговая расписка",sale.buyer,sale.seller,t 2,.whole,yes⟩
def custody : Custody String String := ⟨original,sale.buyer,t 17,yes⟩
def contrary (e : Evidence) : Rebuttal String String := ⟨pay,original.id,t 17,⟨90000,120000⟩,e⟩

namespace P251
/- 6.1/1 · 310:23 · Obligations.Audit.BookExtents.exactRange
Станок № 8, цена 120000, по графику оплата 10 и зачисление 30000 в день 15. Журнал DischargeExamples, расчёт на конец дня. Все записи проходят проверку долга и сторон. · Делимость и объём прекращения
Сарбаш о частичном прекращении. В программе часть задана полуоткрытым отрезком.
К 12 применимо основание прекращения по закону для указанной части денежной цены. В альтернативной истории исходная обязанность неделима.
Поля фактов · lo:начало;hi:конец;divN:делимая;cut:срез
Поля ведомости · valid:границы допустимы;extent:объём записи;due:остаток
На цене 120000 частичное прекращение 40000 даёт 80000, при поздней оплате 50000. Для неделимого предмета разрешено целое.
Вне границ и при обратном порядке концов запись отвергнута. Пустая часть делимой позиции имеет нулевой эффект. -/
def docketKey : String := "Станок № 8, цена 120000, по графику оплата 10 и зачисление 30000 в день 15. Журнал DischargeExamples, расчёт на конец дня. Все записи проходят проверку долга и сторон. · Делимость и объём прекращения"

def inputs : List Input :=
  [hearing docketKey [0,40000,1] 12 30 0,
   hearing docketKey [0,40000,0] 12 30 0,
   hearing docketKey [0,120000,0] 12 30 0,
   hearing docketKey [0,120001,1] 12 30 0,
   hearing docketKey [40001,40000,1] 12 30 0,
   hearing docketKey [20000,40000,1] 12 30 0,
   hearing docketKey [0,40000,1] 15 30 0,
   hearing docketKey [40000,40000,1] 12 30 0]

def actual (ev : Input) : Outcomes :=
  let lo := ev.history.2.getD 0 0
  let hi := ev.history.2.getD 1 0
  let divN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let target := {price with divisible := on divN}
  let row : Discharge.Record String String := ⟨pay,"часть",t 12,.part ⟨lo,hi⟩,yes,.event (.statute "Л") yes⟩
  let b : Book String String := {duties := [delivery,target],records := [row]}
  match target.range row.extent,b.remaining pay (t cut 24) (t 30) with
  | .ok p,.ok n => one [1,p.hi-p.lo,n]
  | .error .scope,.error .scope => one [0,0,0]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let lo := ev.history.2.getD 0 0
  let hi := ev.history.2.getD 1 0
  let divN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  if lo>hi || hi>120000 || (divN==0 && (lo>0 || hi<120000)) then one [0,0,0] else
  one [1,hi-lo,120000-(hi-lo)-(if cut≥15 then 30000 else 0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let lo := ev.history.2.getD 0 0
  let hi := ev.history.2.getD 1 0
  let divN := ev.history.2.getD 2 0
  match sheet with
  | [valid,extent,due] =>
    extent+due≤120000 && (valid==0 || (extent==hi-lo && (divN==1 || extent==120000)))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,40000,80000]],[[0,0,0]],[[1,120000,0]],[[0,0,0]],[[0,0,0]],[[1,20000,100000]],[[1,40000,50000]],[[1,0,120000]]] := by
  rw [trial.replay checked]
  rfl
end P251

namespace P252
/- 6.1/2 · 311:20 · Obligations.Audit.BookPointLoss.noRecord
Станок № 8, цена 120000, по графику оплата 10 и зачисление 30000 в день 15. Журнал DischargeExamples, расчёт на конец дня. Все записи проходят проверку долга и сторон. · Основание и доставка одностороннего уведомления
Сарбаш об одностороннем волеизъявлении. Применены правила главы 2 о получении и периоде предупреждения.
Обе стороны предприниматели, право на выход даёт договор, период предупреждения два дня. 1 получение, 2 считающееся состоявшимся, 0 не доставлено.
Поля фактов · own:тот договор;exitN:выход;service:доставка;dayN:день получения;cut:срез
Поля ведомости · rowN:есть запись;effect:день эффекта;giveN:передать станок;priceN:долг по цене
Запись появляется по известному моменту эффекта, но до 13 передачу не прекращает. Иная сделка или пересмотр цены не создают нужной записи.
Выход направлен на передачу. Судьба взаимной цены вне выбранной записи отдельно не предполагается. -/
def docketKey : String := "Станок № 8, цена 120000, по графику оплата 10 и зачисление 30000 в день 15. Журнал DischargeExamples, расчёт на конец дня. Все записи проходят проверку долга и сторон. · Основание и доставка одностороннего уведомления"

def inputs : List Input :=
  [hearing docketKey [1,1,1,11] 13 30 0,
   hearing docketKey [1,1,1,11] 12 30 0,
   hearing docketKey [0,1,1,11] 13 30 0,
   hearing docketKey [1,0,1,11] 13 30 0,
   hearing docketKey [1,1,0,11] 13 30 0,
   hearing docketKey [1,1,2,11] 13 30 0,
   hearing docketKey [1,1,1,12] 13 30 0]

def actual (ev : Input) : Outcomes :=
  let own := ev.history.2.getD 0 0
  let exitN := ev.history.2.getD 1 0
  let service := ev.history.2.getD 2 0
  let dayN := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let c := {right with reference := if on own then deed else "другой"}
  let deliveryN : UnilateralExercise.Delivery := if service==0 then .undelivered else if service==1 then .received dayN else .deemedDelivered dayN
  let n : UnilateralExercise.Notice c := ⟨if on exitN then "выход" else "изменение",deliveryN,true,false⟩
  let q := noticeRecord c n "выход" give "заявление" "п. 6" .whole
  match balances {emptyBook with records := q.toList} cut with
  | .ok (a,b) => one [bit q.isSome,(q.map fun x => x.when.day).getD 0,a,b]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let own := ev.history.2.getD 0 0
  let exitN := ev.history.2.getD 1 0
  let service := ev.history.2.getD 2 0
  let dayN := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let ok := own*exitN*bit (service>0)
  one [ok,ok*(dayN+2),bit (ok==0 || dayN+2>cut),120000]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [rowN,effect,giveN,priceN] =>
    (effect>0)==(rowN==1) && (giveN==0)==(effect>0 && effect≤cut) && priceN==120000
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,13,0,120000]],[[1,13,1,120000]],[[0,0,1,120000]],[[0,0,1,120000]],[[0,0,1,120000]],[[1,13,0,120000]],[[1,14,1,120000]]] := by
  rw [trial.replay checked]
  rfl
end P252

namespace P253
/- 6.1/3 · 311:43 · Obligations.Audit.BookPointLoss.before
Станок № 8, цена 120000, по графику оплата 10 и зачисление 30000 в день 15. Журнал DischargeExamples, расчёт на конец дня. Все записи проходят проверку долга и сторон. · Обязанность вернуть чертежи после соглашения
Сарбаш о последствиях прекращения. Условие об отдельном действии исследовано на обеих границах времени.
Соглашение 12 о прекращении передачи и 40000 цены. Покупатель должен вернуть чертежи 18 при наступлении условия и действительности соглашения.
Поля фактов · agreed:согласен покупатель;met:условие;cut:срез
Поля ведомости · machine:передача;money:цена;drawings:должен вернуть покупатель
Передача прекращается 12. На 17 цены осталось 50000 и обязанности вернуть чертежи ещё нет. На 18 она появляется при выполненном условии.
Срез предполагает отсутствие самостоятельного исполнения новой обязанности. -/
def docketKey : String := "Станок № 8, цена 120000, по графику оплата 10 и зачисление 30000 в день 15. Журнал DischargeExamples, расчёт на конец дня. Все записи проходят проверку долга и сторон. · Обязанность вернуть чертежи после соглашения"

def inputs : List Input :=
  [hearing docketKey [1,1] 18 30 0,
   hearing docketKey [1,1] 17 30 0,
   hearing docketKey [1,1] 12 30 0,
   hearing docketKey [1,1] 11 30 0,
   hearing docketKey [1,0] 18 30 0,
   hearing docketKey [0,1] 18 30 0,
   hearing docketKey [1,1] 19 30 0]

def actual (ev : Input) : Outcomes :=
  let agreed := ev.history.2.getD 0 0
  let met := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let b := agreement {terms with rightAssented := if on agreed then yes else no}
  let e := {result with conditionMet := if on met then yes else no}
  match balances b cut,b.consequence e (t cut 24) (t 30) with
  | .ok (x,y),.ok opt => one [x,y,bit (opt.any fun o => o.debtor==sale.buyer && o.creditor==sale.seller)]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let agreed := ev.history.2.getD 0 0
  let met := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let p := agreed*bit (cut≥12)
  one [1-p,120000-40000*p-30000*bit (cut≥15),p*met*bit (cut≥18)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [machine,money,drawings] =>
    money+40000*(1-machine)+30000*bit (cut≥15)==120000 && drawings+machine≤1 && (drawings==0 || cut≥18)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,50000,1]],[[0,50000,0]],[[0,80000,0]],[[1,120000,0]],[[0,50000,0]],[[1,90000,0]],[[0,50000,1]]] := by
  rw [trial.replay checked]
  rfl
end P253

end Obligations.Audit.Trial272.EndBook
