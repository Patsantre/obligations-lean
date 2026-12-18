import Audit.Trial272.Kernel
import Audit.BookPointLossPrice
import Audit.DefaultInterestConsistency
import Obligations.DefaultInterest

namespace Obligations.Audit.Trial272.Interest
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages Damages.DefaultInterest
def tariff : Rates Nat :=
  {depositsFrom := 1,keyFrom := 2,ruble := 9,year := fun _ => .common,deposits := fun _ _ _ => none,keyRate := fun _ => some 36500}
def debt (x : Nat) : Security.Installments Nat Nat :=
  ⟨2,4,5,1,10000,[⟨2,10000⟩],rfl,if x==0 then [] else [⟨3,x⟩]⟩
def ledger (s : Security.Installments Nat Nat) (day : Nat) :=
  ofInstallments 1 3 9 6 s day (atDay 10) tariff (fun _ => .liable)
def report (expense i y : Nat) : File Nat Nat :=
  let r := (ledger (debt 0) 3).ref
  {ref := r,market := {place := 1,currency := 9},completeThrough := atDay 10,heads := [⟨7,atDay 3,.decided true (atDay 4),.actual (.established expense (atDay 4))⟩],receipts := [⟨r,10,9,atDay 4,atDay 4,.paidInterest395,i⟩,⟨r,11,9,atDay 4,atDay 4,.paidDamages,y⟩]}

namespace P215
/- 5.4/1 · 266:7 · Obligations.Audit.DefaultInterestConsistency.claims_result
Цена 10000 по договору 1, долг 2, должник 4 и кредитор 5. Условный масштаб 36500 базисных пунктов при 365 днях даёт 1% за день без округления. Это тестовые ставки. По общему графику срок 2 и начало просрочки 3, в опыте разбиения график особый. · Раздельные остатки процентов и убытков
Сарбаш о процентах за просрочку. Порядок зачёта переплаты из модели.
На 4 установлен ущерб 220. Платёж в счёт цены закрывает базу следующих дней, отдельные выплаты по процентам и возмещению приходятся на 4.
Поля фактов · x:в основной долг 3;i:проценты 4;y:по убыткам 4
Поля ведомости · gross:начислено;charge:осталось процентов;remedy:осталось убытков;principal:долг
При погашении половины цены остаются 130 процентов и 60 возмещения. Перенос платежа на другой день или на другое основание влияет на разные статьи.
Закрытие основного долга 3 не исключает начисления за этот день. Все расчёты в целых единицах. -/
def docketKey : String := "Цена 10000 по договору 1, долг 2, должник 4 и кредитор 5. Условный масштаб 36500 базисных пунктов при 365 днях даёт 1% за день без округления. Это тестовые ставки. По общему графику срок 2 и начало просрочки 3, в опыте разбиения график особый. · Раздельные остатки процентов и убытков"

def inputs : List Input :=
  [hearing docketKey [5000,20,10] 4 4 0,
   hearing docketKey [10000,20,10] 4 4 0,
   hearing docketKey [0,20,10] 4 4 0,
   hearing docketKey [5000,160,10] 4 4 0,
   hearing docketKey [5000,20,80] 4 4 0,
   hearing docketKey [5000,20,200] 4 4 0,
   hearing docketKey [5000,0,10] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let x := ev.history.2.getD 0 0
  let i := ev.history.2.getD 1 0
  let y := ev.history.2.getD 2 0
  let s := debt x
  let f := report 220 i y
  match (ledger s 3).claims f ev.cut ev.knownThrough with
  | .ok c =>
    match c.interest,c.damages with
    | .ok a,.ok b => one [c.accrued.amount,a,b,(s.position 4).balance]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let x := ev.history.2.getD 0 0
  let i := ev.history.2.getD 1 0
  let y := ev.history.2.getD 2 0
  let n := (20000-x)/100
  let a := 220-(i+y)
  let z := min a (n-i)
  one [n,z,a-z,10000-x]

def balance (ev : Input) (sheet : Record) : Bool :=
  let x := ev.history.2.getD 0 0
  let i := ev.history.2.getD 1 0
  let y := ev.history.2.getD 2 0
  match sheet with
  | [gross,charge,remedy,principal] =>
    principal+x==10000 && charge+remedy==220-(i+y) && charge≤gross && gross*100==principal+10000
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[150,130,60,5000]],[[100,80,110,0]],[[200,180,10,10000]],[[150,0,50,5000]],[[150,120,0,5000]],[[150,0,0,5000]],[[150,150,60,5000]]] := by
  rw [trial.replay checked]
  rfl
end P215

namespace P216
/- 5.4/2 · 268:44 · Obligations.Damages.DefaultInterest.interestAndUncoveredLoss
Цена 10000 по договору 1, долг 2, должник 4 и кредитор 5. Условный масштаб 36500 базисных пунктов при 365 днях даёт 1% за день без округления. Это тестовые ставки. По общему графику срок 2 и начало просрочки 3, в опыте разбиения график особый. · Убытки в непокрытой части
Сарбаш о зачётном характере процентов. Независимая проверка общего предела до платежей.
Расход по подтверждённой статье 7 относится к тому же эпизоду. Платежей по санкциям нет. Исследуем обе стороны границы начисленной суммы.
Поля фактов · costN:расход;x:погашено основного долга
Поля ведомости · charge:проценты;net:добавочные убытки;total:обе суммы
На 149 и 150 дополнительных убытков нет. При 151 добавляется только 1. Изменение основной оплаты сдвигает этот рубеж.
Размер потери установлен независимо, нет договорной неустойки. -/
def docketKey : String := "Цена 10000 по договору 1, долг 2, должник 4 и кредитор 5. Условный масштаб 36500 базисных пунктов при 365 днях даёт 1% за день без округления. Это тестовые ставки. По общему графику срок 2 и начало просрочки 3, в опыте разбиения график особый. · Убытки в непокрытой части"

def inputs : List Input :=
  [hearing docketKey [151,5000] 4 4 0,
   hearing docketKey [150,5000] 4 4 0,
   hearing docketKey [149,5000] 4 4 0,
   hearing docketKey [151,0] 4 4 0,
   hearing docketKey [151,10000] 4 4 0,
   hearing docketKey [0,5000] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let costN := ev.history.2.getD 0 0
  let x := ev.history.2.getD 1 0
  let f := report costN 0 0
  match (ledger (debt x) 3).claims f ev.cut ev.knownThrough,f.assessLoss [] ev.cut ev.knownThrough with
  | .ok c,.ok s =>
    match c.interest,c.damages with
    | .ok a,.ok b =>
      let v := uncoveredLoss a s.net
      one [a,v,a+b]
    | _,_ => []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let costN := ev.history.2.getD 0 0
  let x := ev.history.2.getD 1 0
  let n := 100+(10000-x)/100
  one [n,max n costN-n,max n costN]

def balance (ev : Input) (sheet : Record) : Bool :=
  let costN := ev.history.2.getD 0 0
  match sheet with
  | [charge,net,total] =>
    total==charge+net && total==max costN charge
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[150,1,151]],[[150,0,150]],[[150,0,150]],[[200,0,200]],[[100,51,151]],[[150,0,150]]] := by
  rw [trial.replay checked]
  rfl

theorem total (i n : Nat) : i + uncoveredLoss i n = max i n := interestAndUncoveredLoss i n
end P216

namespace P217
/- 5.4/3 · 269:28 · Obligations.Damages.DefaultInterest.episode_partition
Цена 10000 по договору 1, долг 2, должник 4 и кредитор 5. Условный масштаб 36500 базисных пунктов при 365 днях даёт 1% за день без округления. Это тестовые ставки. По общему графику срок 2 и начало просрочки 3, в опыте разбиения график особый. · Разрывы просрочки в одном графике
Сарбаш о периоде начислений. Реконструкция уникального начала непрерывного эпизода.
Взносы по 5000 со сроками 2 и 4. Единственный платёж по основному долгу, зачисление на конец указанного дня. Начисления заново собираются по всем началам.
Поля фактов · paidN:зачислено;dayN:платёж;cut:срез
Поля ведомости · episodes:число периодов;startN:первый;nextN:второй;charge:сумма процентов
Оплата 5000 в день 3 разрывает эпизоды. Недоплата 100 соединяет их и даёт 50+1+51. Полная своевременная оплата исключает оба.
Проверены неперекрывающиеся эпизоды без освобождений и смены ставки. -/
def docketKey : String := "Цена 10000 по договору 1, долг 2, должник 4 и кредитор 5. Условный масштаб 36500 базисных пунктов при 365 днях даёт 1% за день без округления. Это тестовые ставки. По общему графику срок 2 и начало просрочки 3, в опыте разбиения график особый. · Разрывы просрочки в одном графике"

def inputs : List Input :=
  [hearing docketKey [5000,3] 5 10 0,
   hearing docketKey [5000,4] 5 10 0,
   hearing docketKey [5000,2] 5 10 0,
   hearing docketKey [4900,3] 5 10 0,
   hearing docketKey [5000,3] 4 10 0,
   hearing docketKey [5000,3] 6 10 0,
   hearing docketKey [10000,3] 5 10 0,
   hearing docketKey [10000,2] 5 10 0]

def actual (ev : Input) : Outcomes :=
  let paidN := ev.history.2.getD 0 0
  let dayN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let s : Security.Installments Nat Nat := ⟨2,4,5,1,10000,[⟨2,5000⟩,⟨4,5000⟩],rfl,[⟨dayN,paidN⟩]⟩
  let periods := installmentStarts s cut
  let amounts := periods.mapM (fun d => ((ledger s d).accrued ev.cut ev.knownThrough).map Accrued.amount)
  match amounts with
  | .ok xs => one [periods.length,periods.getD 0 0,periods.getD 1 0,xs.foldl (·+·) 0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let paidN := ev.history.2.getD 0 0
  let dayN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let bal := fun d : Nat => ((if d>2 then 5000 else 0)+(if d>4 then 5000 else 0))-(if d>dayN then paidN else 0)
  let has3 := bal 3>0
  let has5 := cut≥5 && bal 5>0
  let again := decide has3 && has5 && bal 4==0
  let first := if has3 then 3 else if has5 then 5 else 0
  let chargeN := (bal 3+bal 4+(cut-4)*bal 5)/100
  one [bit (first>0)+bit again,first,5*bit again,chargeN]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [episodes,startN,nextN,charge] =>
    episodes≤2 && (startN>0)==(episodes>0) && (nextN>0)==(episodes==2) && (charge>0)==(episodes>0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,3,5,100]],[[1,3,0,150]],[[1,5,0,50]],[[1,3,0,102]],[[1,3,0,50]],[[2,3,5,150]],[[1,3,0,50]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem onlyStart (b : Nat → Nat) (day last : Nat) (zero : b 1=0) (a : 1<day) (z : day≤last) :
    0<b day ↔ ∃ s, s ∈ episodeStarts b 1 last ∧ inEpisode b s day ∧
      ∀ t, t ∈ episodeStarts b 1 last → inEpisode b t day → t=s := episode_partition b 1 last day zero a z
end P217

end Obligations.Audit.Trial272.Interest
