import Audit.Trial272.Kernel
import Audit.BookRemedyProbe
import Audit.BookRemedyTests
import Audit.Trial272.WorkLoss
import Obligations.PenaltyRecovery

namespace Obligations.Audit.Trial272.Recover
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages Penalty WorkLoss
def fine (n : Nat) :=
  let i : Incident Nat Nat := ⟨2,4,5,.contract,fun d => if d==4 then some 100 else none,fun _ => .liable⟩
  (i.assess ⟨.contract,⟨n,0,none⟩⟩ ⟨4,none⟩ 4).amount .exact
def records (expense x y : Nat) :=
  let f := lossBook [⟨7,atDay 4,proved,.actual (.established expense (atDay 5))⟩]
  {f with receipts := [⟨f.ref,10,9,atDay 5,atDay 5,.paidPenalty,x⟩,⟨f.ref,11,9,atDay 6,atDay 6,.paidDamages,y⟩]}

namespace P213
/- 5.3/1 · 263:40 · Obligations.Audit.BookRemedy.exact
Эпизод 3 дня 4. Фиксированный штраф по главе 3 без судебного снижения, одна статья ущерба 7 по главе 5. Погашения по штрафу и убыткам имеют собственные идентификаторы 10 и 11. · Одинаковые начисления и разные остатки
Сарбаш о режимах взыскания. Сравнение их функций от двух оплат является реконструкцией.
Фиксированный штраф 50. Исключительный режим сравнивается с зачётным либо с выбором неустойки. Юридическая квалификация во втором варианте меняется отдельно.
Поля фактов · expense:понесено;paidN:погашено убытков;kindN:0 зачёт 1 выбор штрафа
Поля ведомости · pen:штраф по первому режиму;due:убытки по первому;pen2:исключительная;here:равны на текущей оплате;alwaysN:равны при любых оплатах
Равенство до платежа не переносится на все остатки. При 40 убытков уплата 1 по ним уменьшает только зачётную санкцию. Исключительная и выбранная совпадают.
Сравнение касается денежных остатков. Основания и процедура выбора не объявляются равнозначными. -/
def docketKey : String := "Эпизод 3 дня 4. Фиксированный штраф по главе 3 без судебного снижения, одна статья ущерба 7 по главе 5. Погашения по штрафу и убыткам имеют собственные идентификаторы 10 и 11. · Одинаковые начисления и разные остатки"

def inputs : List Input :=
  [hearing docketKey [40,1,0] 6 6 0,
   hearing docketKey [40,0,0] 6 6 0,
   hearing docketKey [40,1,1] 6 6 0,
   hearing docketKey [60,1,0] 6 6 0,
   hearing docketKey [60,1,1] 6 6 0,
   hearing docketKey [40,50,0] 6 6 0,
   hearing docketKey [40,0,1] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let expense := ev.history.2.getD 0 0
  let paidN := ev.history.2.getD 1 0
  let kindN := ev.history.2.getD 2 0
  let f := records expense 0 paidN
  match fine 50,f.assessLoss [] ev.cut ev.knownThrough,f.entries ev.cut ev.knownThrough with
  | .ok s,.ok l,.ok xs =>
    let m : BookRemedy.Model := ⟨if kindN==0 then .offset else .choosePenalty,s,l.net⟩
    let n : BookRemedy.Model := ⟨.exclusive,s,l.net⟩
    let a := BookRemedy.result m 0 (sumCredits xs .paidDamages)
    let b := BookRemedy.result n 0 (sumCredits xs .paidDamages)
    one [a.1,a.2,b.1,bit (a==b),bit (BookRemedy.probe m n)]
  | _,_,_ => []

def separate (ev : Input) : Outcomes :=
  let expense := ev.history.2.getD 0 0
  let paidN := ev.history.2.getD 1 0
  let kindN := ev.history.2.getD 2 0
  if kindN==1 then one [50,0,50,1,1] else
  let x := max 50 expense-paidN
  one [min x 50,x-50,50,bit (x==50),0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let expense := ev.history.2.getD 0 0
  match sheet with
  | [pen,due,pen2,here,alwaysN] =>
    pen+due≤max 50 expense && pen2==50 && alwaysN≤here && (here==1)==(pen==pen2 && due==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[49,0,50,0,0]],[[50,0,50,1,0]],[[50,0,50,1,1]],[[50,9,50,0,0]],[[50,0,50,1,1]],[[0,0,50,0,0]],[[50,0,50,1,1]]] := by
  rw [trial.replay checked]
  rfl

theorem allPayments (m n : BookRemedy.Model) : BookRemedy.probe m n = true ↔
    ∀ x y, BookRemedy.result m x y = BookRemedy.result n x y := BookRemedy.computed m n
end P213

namespace P214
/- 5.3/2 · 265:24 · Obligations.Damages.PenaltyRecovery.offset_settlement_bounded
Эпизод 3 дня 4. Фиксированный штраф по главе 3 без судебного снижения, одна статья ущерба 7 по главе 5. Погашения по штрафу и убыткам имеют собственные идентификаторы 10 и 11. · Предел именно на непокрытый убыток
Сарбаш о зачётной санкции. Установлено применение законного предела к убыткам в этом деле.
Ущерб, фиксированный тариф и общий предел на убытки известны. Переплата по одному из требований засчитывается в другое в пределах остатка.
Поля фактов · expense:ущерб;fee:тариф;capN:предел убытков;x:за штраф;y:за убытки
Поля ведомости · pen:остаток штрафа;due:остаток возмещения;sumN:итого
Сумма 40 плюс min(30,100−40) даёт 70. При уплате 50 по штрафу оставшиеся 20 относятся только к убыткам.
Нет процентов и дополнительных оснований снижения в этом расчёте. -/
def docketKey : String := "Эпизод 3 дня 4. Фиксированный штраф по главе 3 без судебного снижения, одна статья ущерба 7 по главе 5. Погашения по штрафу и убыткам имеют собственные идентификаторы 10 и 11. · Предел именно на непокрытый убыток"

def inputs : List Input :=
  [hearing docketKey [100,40,30,0,0] 6 6 0,
   hearing docketKey [100,40,0,0,0] 6 6 0,
   hearing docketKey [100,40,90,0,0] 6 6 0,
   hearing docketKey [100,40,30,50,0] 6 6 0,
   hearing docketKey [100,40,30,0,50] 6 6 0,
   hearing docketKey [100,40,30,50,20] 6 6 0,
   hearing docketKey [30,40,30,0,0] 6 6 0,
   hearing docketKey [100,10,30,0,0] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let expense := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let x := ev.history.2.getD 3 0
  let y := ev.history.2.getD 4 0
  let f := {records expense x y with limit := .byLaw capN}
  match fine fee with
  | .ok s =>
    let r := PenaltyRecovery.settleAmounts f (.ok true) .offset (.ok s) (.ok 0) ev.cut ev.knownThrough false
    match r.penalty,r.damages with
    | .ok a,.ok b => one [a,b,a+b]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let expense := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let x := ev.history.2.getD 3 0
  let y := ev.history.2.getD 4 0
  let other := min (expense-fee) capN
  let r := fee+other-(x+y)
  let u := min r (fee-x)
  one [u,r-u,r]

def balance (ev : Input) (sheet : Record) : Bool :=
  let expense := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let x := ev.history.2.getD 3 0
  let y := ev.history.2.getD 4 0
  match sheet with
  | [pen,due,sumN] =>
    sumN==pen+due && due≤capN && pen≤fee && sumN==fee+min capN (expense-fee)-(x+y)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[40,30,70]],[[40,0,40]],[[40,60,100]],[[0,20,20]],[[20,0,20]],[[0,0,0]],[[40,0,40]],[[10,30,40]]] := by
  rw [trial.replay checked]
  rfl
end P214

end Obligations.Audit.Trial272.Recover
