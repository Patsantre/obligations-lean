import Audit.Trial272.Kernel
import Audit.BookPointClaimsTitle
import Obligations.StatutoryTransfer

namespace Obligations.Audit.Trial272.Insurance
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer
abbrev DebtFile := ClaimTransfer.File Nat Nat Nat
def debtFile (cash : Bool) (paid : Nat) : DebtFile :=
  let f := BookAssent.deal cash false .book2016
  {f with payments := if paid==0 then [] else [⟨1,41,⟨3,0⟩,.pay ⟨2,3,4,paid,false⟩⟩]}
def titleSheet (f : DebtFile) (day : Nat) :=
  match f.atTime ⟨day,0⟩ with
  | .ok s => [bit s.finding.passes,s.holder,s.holderBalance,s.retained,s.discharged]
  | _ => []

def insurer (cause : Statutory.Funding) (amount link prior : Nat) : Statutory.Case Nat Nat Nat :=
  let credit : Statutory.Credit Nat Nat Nat := ⟨71,5,link,99,6,3,4,⟨5,0⟩,amount,some amount⟩
  {ledger := debtFile true prior, basis := .performance cause 99, receipts := ⟨[credit],some ⟨5,0⟩,some ⟨6,0⟩⟩}

namespace P175
/- 4.6/1 · 222:36 · Obligations.ClaimTransfer.Statutory.intentionalLoss
Вред причинён лицом 2, потерпевший 3. Имущественный ущерб 100 по долгу 1. Страховщик 6 выплатил по полису 99 в день 5. Банковская выписка стала доступна в день 6 · Умышленный ущерб и оговорка об исключении перехода
Сарбаш в профиле страховой суброгации. Исключение не блокирует переход при умысле, если страхование и ущерб относятся к одному случаю.
До страховой выплаты в день 3 получено 20. В выписке отдельно указаны покрываемый риск и идентификатор долга. Сумма выплаты 60 либо 90.
Поля фактов · excluded:исключение;intent:умысел;same:вред тот же;link:номер долга;cash:выплата;seen:известно по
Поля ведомости · status:1 переход 0 нет 2 нет выписки;insurer:право 6;victim:право 3;done:погашено
При умышленном вреде и совпадающем риске переход на 60 оставляет 20 потерпевшему. Без умысла та же оговорка блокирует переход. Размер не превышает 80.
Нет вывода о вине из платежа. Предмет страхования и умысел установлены извне. Без выписки распределение суммы открыто. -/
def docketKey : String := "Вред причинён лицом 2, потерпевший 3. Имущественный ущерб 100 по долгу 1. Страховщик 6 выплатил по полису 99 в день 5. Банковская выписка стала доступна в день 6 · Умышленный ущерб и оговорка об исключении перехода"

def inputs : List Input :=
  [hearing docketKey [1,1,1,1,60] 5 6 0,
   hearing docketKey [1,0,1,1,60] 5 6 0,
   hearing docketKey [0,0,1,1,60] 5 6 0,
   hearing docketKey [1,1,0,1,60] 5 6 0,
   hearing docketKey [1,1,1,8,60] 5 6 0,
   hearing docketKey [1,1,1,1,90] 5 6 0,
   hearing docketKey [1,1,1,1,60] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let excluded := ev.history.2.getD 0 0
  let intent := ev.history.2.getD 1 0
  let same := ev.history.2.getD 2 0
  let link := ev.history.2.getD 3 0
  let cash := ev.history.2.getD 4 0
  let seen := ev.knownThrough.day
  let cause := Statutory.Funding.insurance true (on same) (on excluded) (on intent)
  let c := insurer cause cash link 20
  match c.atTime ⟨5,0⟩ ⟨seen,0⟩ with
  | .ok s =>
    let a := if s.holder==6 then s.holderBalance else 0
    one [bit s.finding.passes,a,s.remaining-a,s.discharged]
  | .error .receiptEvidence => one [2,0,0,20]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let excluded := ev.history.2.getD 0 0
  let intent := ev.history.2.getD 1 0
  let same := ev.history.2.getD 2 0
  let link := ev.history.2.getD 3 0
  let cash := ev.history.2.getD 4 0
  let seen := ev.knownThrough.day
  if seen<6 then one [2,0,0,20] else
  let yes := same*bit (link==1 && (excluded==0 || intent==1))
  let n := yes*min cash 80
  one [yes,n,80-n,20]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cash := ev.history.2.getD 4 0
  match sheet with
  | [status,insurer,victim,done] =>
    insurer≤cash && done==20 && (status==2 || insurer+victim+done==100)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,60,20,20]],[[0,0,80,20]],[[1,60,20,20]],[[0,0,80,20]],[[0,0,80,20]],[[1,80,0,20]],[[2,0,0,20]]] := by
  rw [trial.replay checked]
  rfl
end P175

namespace P176
/- 4.6/2 · 224:5 · Obligations.Audit.BookPointClaims.nature
Вред причинён лицом 2, потерпевший 3. Имущественный ущерб 100 по долгу 1. Страховщик 6 выплатил по полису 99 в день 5. Банковская выписка стала доступна в день 6 · Есть ли договорная форма, договорный момент и гарантия продавца при переходе по закону
Сарбаш о пределах применения правил уступки. Специальные отступления здесь вымышлены для проверки механизма исключений.
Страховщик выплатил все 100, должник без уведомления впоследствии уплатил 20 прежнему кредитору. Особое правило 1 форма, 2 момент, 3 ответственность продавца, 4 передача поступлений. Значение 0 означает его отсутствие.
Поля фактов · targetN:номер правила;replaceN:есть замена;paid:поступило старому
Поля ведомости · formRule:форма;timeRule:момент;warranty:ответственность;turn:передача;due:от 3 к 6;left:у страховщика;pending:нужна спецнорма
Коды 0 по природе не применяется, 1 обычно, 2 специально исключено, 3 специальный режим. При обычной передаче 20 причитается страховщику, ещё 80 у должника.
Для трёх договорных положений наблюдается именно применимость. Из специального режима не делается вывод о его содержании или автоматическом изменении титула. -/
def docketKey : String := "Вред причинён лицом 2, потерпевший 3. Имущественный ущерб 100 по долгу 1. Страховщик 6 выплатил по полису 99 в день 5. Банковская выписка стала доступна в день 6 · Есть ли договорная форма, договорный момент и гарантия продавца при переходе по закону"

def inputs : List Input :=
  [hearing docketKey [0,0,20] 7 7 0,
   hearing docketKey [1,0,20] 7 7 0,
   hearing docketKey [1,1,20] 7 7 0,
   hearing docketKey [2,1,20] 7 7 0,
   hearing docketKey [3,1,20] 7 7 0,
   hearing docketKey [4,1,20] 7 7 0,
   hearing docketKey [4,0,20] 7 7 0,
   hearing docketKey [0,0,10] 7 7 0]

def actual (ev : Input) : Outcomes :=
  let targetN := ev.history.2.getD 0 0
  let replaceN := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let base := insurer (.insurance true true false false) 100 1 0
  let row : Entry Nat (Posting Nat Nat Nat) := ⟨1,76,⟨6,1⟩,.pay ⟨2,3,4,paid,false⟩⟩
  let k : Statutory.Rule := match targetN with | 1 => .agreementForm | 2 => .timeByContract | 3 => .sellerWarranty | _ => .turnOverCollections
  let rules : List (Statutory.Departure Nat) := if targetN==0 then [] else [⟨k,.otherStatute 77,on replaceN,.pending⟩]
  let c := {base with ledger := {base.ledger with payments := [row]},departures := rules}
  let read := fun (r : Statutory.Rule) => match c.basis.application r c.departures with
    | .ok .natureOfTransfer => 0
    | .ok .ordinary => 1
    | .ok (.excluded _) => 2
    | .ok (.special _) => 3
    | _ => 9
  let t : Surety.Moment := ⟨7,0⟩
  let due := match c.turnover t t (fun _ n => n) with
    | .ok (some ⟨3,6,.perform n⟩) => (n,0)
    | .ok none => (0,0)
    | .error .legalBasis => (0,1)
    | _ => (0,9)
  match c.atTime t t with
  | .ok s => one [read .agreementForm,read .timeByContract,read .sellerWarranty,read .turnOverCollections,due.1,s.holderBalance,due.2]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let targetN := ev.history.2.getD 0 0
  let replaceN := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let k := 2+replaceN
  let x := bit (targetN==4)
  one [k*bit (targetN==1),k*bit (targetN==2),k*bit (targetN==3),1-x+x*k,(1-x)*paid,100-paid,x*replaceN]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 2 0
  match sheet with
  | [_,_,_,turn,due,left,pending] =>
    left+paid==100 && due≤paid && (pending==0 || turn==3)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,7,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,0,1,20,80,0]],[[2,0,0,1,20,80,0]],[[3,0,0,1,20,80,0]],[[0,3,0,1,20,80,0]],[[0,0,3,1,20,80,0]],[[0,0,0,3,0,80,1]],[[0,0,0,2,0,80,0]],[[0,0,0,1,10,90,0]]] := by
  rw [trial.replay checked]
  rfl
end P176

end Obligations.Audit.Trial272.Insurance
