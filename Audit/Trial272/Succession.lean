import Audit.Trial272.Kernel
import Audit.BookInheritanceTimeline
import Audit.BookPackageTests
import Obligations.StatutoryDebt

namespace Obligations.Audit.Trial272.Succession
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open StatutoryDebt
def eventRef : Ref Nat Nat := ⟨1,2,44,6,5,atDay 2⟩
def sourceDebt := (BookInvoke.file 100 .release).debt

namespace P201
/- 4.15/1 · 247:24 · Obligations.Audit.BookInheritance.timeline
Первые два дела основаны на одном исходном долге 2 из договора 1 кредитору 5 на сумму 100. Событие 44 в день 2. Договор подряда в третьем деле имеет собственную историю. · Наследственный предел на двух датах
Сарбаш о пределах наследства. Реконструкция единого неубывающего расходования и контроль выписки.
Единственный принявший наследник 7. Другой долг наследодателя оплачен 4, по проверяемому долгу 7 платит 6. Вход содержит рыночную стоимость и два платежа.
Поля фактов · capN:стоимость;otherN:платёж по иному долгу;paidN:по данному долгу;cut:срез
Поля ведомости · debt:общий остаток;firstN:доступно на 5;nowN:доступно на срез;fits:согласованы обе даты
Другой долг сокращает доступное наследство, но не остаток этого долга. При исчерпании имущества взыскание нулевое при положительном остатке.
Числа судебных выписок в дополнительном контрпримере проверяются как сообщения, в основной истории вычислены из журнала. -/
def docketKey : String := "Первые два дела основаны на одном исходном долге 2 из договора 1 кредитору 5 на сумму 100. Событие 44 в день 2. Договор подряда в третьем деле имеет собственную историю. · Наследственный предел на двух датах"

def inputs : List Input :=
  [hearing docketKey [70,20,10] 6 10 0,
   hearing docketKey [70,20,10] 5 10 0,
   hearing docketKey [70,60,10] 6 10 0,
   hearing docketKey [70,20,50] 6 10 0,
   hearing docketKey [130,20,10] 6 10 0,
   hearing docketKey [70,10,10] 6 10 0,
   hearing docketKey [70,20,11] 6 10 0]

def actual (ev : Input) : Outcomes :=
  let capN := ev.history.2.getD 0 0
  let otherN := ev.history.2.getD 1 0
  let paidN := ev.history.2.getD 2 0
  let yes := ClaimTransfer.Statutory.Evidence.decided true (atDay 3)
  let c : Case Nat Nat Nat := {ref := eventRef,debt := sourceDebt,ground := .inheritance yes yes yes [⟨7,yes,some capN⟩],establishedThrough := atDay 10,otherEstatePayments := [⟨44,8,atDay 4,(7,otherN)⟩],journal := [⟨2,9,atDay 6,.external ⟨7,5,8,paidN,.principal⟩⟩]}
  match c.balance (atDay 5) ev.knownThrough (fun _ n => n),c.balance ev.cut ev.knownThrough (fun _ n => n) with
  | .ok p,.ok q =>
    let a := p.recoverable.getD 999
    let b := q.recoverable.getD 999
    let u := otherN+(100-q.afterPayments)
    let ok := BookInheritance.test capN 0 [⟨p.afterPayments,otherN,otherN,a⟩,⟨q.afterPayments,u,u,b⟩]
    one [q.afterPayments,a,b,bit ok]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let capN := ev.history.2.getD 0 0
  let otherN := ev.history.2.getD 1 0
  let paidN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let x := min 100 (capN-otherN)
  let y := if cut==5 then 0 else paidN
  one [100-y,x,x-y,bit (otherN+y≤capN)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let capN := ev.history.2.getD 0 0
  let otherN := ev.history.2.getD 1 0
  match sheet with
  | [debt,firstN,nowN,fits] =>
    nowN+100==firstN+debt && nowN≤debt && nowN+otherN≤capN && fits==1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[90,50,40,1]],[[100,50,50,1]],[[90,10,0,1]],[[50,50,0,1]],[[90,100,90,1]],[[90,60,50,1]],[[89,50,39,1]]] := by
  rw [trial.replay checked]
  rfl

open BookInheritance in
theorem incompatibleReports :
    let a : Row := ⟨1,0,1,0⟩
    let b : Row := ⟨1,0,1,1⟩
    History 7 1 0 [a] ∧ History 7 1 0 [b] ∧ ¬ History 7 1 0 [a,b] := by
  dsimp only
  rw [← timeline,← timeline,← timeline]
  decide
end P201

namespace P202
/- 4.15/2 · 248:6 · Obligations.StatutoryDebt.Case.ordinaryIgnoresAssents
Первые два дела основаны на одном исходном долге 2 из договора 1 кредитору 5 на сумму 100. Событие 44 в день 2. Договор подряда в третьем деле имеет собственную историю. · Общее правило о согласии при законном переходе
Сарбаш о независимости от воли кредитора. Специальная норма условная, без обратной силы.
Установлен предусмотренный законом факт. При особом режиме требуется одобрение кредитора, до него сохраняется прежний должник. Заявление в день 4.
Поля фактов · special:особое правило;vote:0 нет 1 отказ 2 согласие;cut:срез
Поля ведомости · debtor:обязанный;stamp:начало перехода;pending:ждём согласия;amount:к взысканию
Различие согласия и отказа имеет эффект только при специальном условии. Обычный переход на 2 не переносится из-за доказательства на 3.
Событие в примере задано условной нормой. Наличие такой нормы в конкретном споре не установлено. -/
def docketKey : String := "Первые два дела основаны на одном исходном долге 2 из договора 1 кредитору 5 на сумму 100. Событие 44 в день 2. Договор подряда в третьем деле имеет собственную историю. · Общее правило о согласии при законном переходе"

def inputs : List Input :=
  [hearing docketKey [0,1] 5 10 0,
   hearing docketKey [1,1] 5 10 0,
   hearing docketKey [0,0] 5 10 0,
   hearing docketKey [0,2] 5 10 0,
   hearing docketKey [1,2] 5 10 0,
   hearing docketKey [1,2] 3 10 0,
   hearing docketKey [0,1] 1 10 0,
   hearing docketKey [0,1] 2 10 0]

def actual (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let vote := ev.history.2.getD 1 0
  let c : Case Nat Nat Nat := {ref := eventRef,debt := sourceDebt,ground := .otherLaw 55 (.decided true (atDay 3)) 7,establishedThrough := atDay 10,consent := if on special then .required (.statute 55) true false else .ordinary,assents := if vote==0 then [] else [⟨eventRef,5,[7],atDay 4,atDay 4,vote==2⟩]}
  match c.balance ev.cut ev.knownThrough (fun _ n => n) with
  | .ok p =>
    match p.claims with
    | [⟨who,5,.perform n⟩] => one [who,(p.effective.map Surety.Moment.day).getD 0,bit (p.stage==.awaitingConsent),n]
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let vote := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if cut<2 then one [6,0,0,100] else if special==0 then one [7,2,0,100]
  else if cut≥4 && vote==2 then one [7,4,0,100] else one [6,0,1,100]

def balance (ev : Input) (sheet : Record) : Bool :=
  let special := ev.history.2.getD 0 0
  let cut := ev.cut.day
  match sheet with
  | [debtor,stamp,pending,amount] =>
    stamp≤cut && (debtor==7)==(stamp>0) && amount==100 && (pending==0 || (special==1 && debtor==6))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[7,2,0,100]],[[6,0,1,100]],[[7,2,0,100]],[[7,2,0,100]],[[7,4,0,100]],[[6,0,1,100]],[[6,0,0,100]],[[7,2,0,100]]] := by
  rw [trial.replay checked]
  rfl

theorem votes (c : Case Nat Nat Nat) (h : c.consent = .ordinary) (vs : List (Assent Nat Nat)) (t u : Surety.Moment) :
    ({c with assents := vs}).balance t u (fun _ n => n) = c.balance t u (fun _ n => n) := c.balanceIgnoresAssents h vs t u _
end P202

namespace P203
/- 4.16/§ · 248:23 · Obligations.Audit.BookPackage.casesOfWork
Первые два дела основаны на одном исходном долге 2 из договора 1 кредитору 5 на сумму 100. Событие 44 в день 2. Договор подряда в третьем деле имеет собственную историю. · Судьба требования цены и обязанности выполнить работы
Сарбаш о передаче договора. Решение о делимости дано как заключение по условиям конкретного договора, видимое с 22.
Согласие заказчика завершает оформление 10. Подряд на 10 секций за 10000, до перехода оплачено 3000, выполнено 4. Проверяется распределение позиций, без позднейших проводок.
Поля фактов · bad:0 нет порока 1 работы 2 цена 3 оба;sep:1 подтверждена делимость;cut:срез;seen:известно по
Поля ведомости · priceN:перешла цена;workN:перешли работы;voidPrice:порок цены;voidWork:порок работ;gapN:нет заключения;cash:цена у нового;todo:объём у нового
При пороке работ у нового подрядчика остаётся только требование 7000, при пороке цены только обязанность выполнить 6 секций, если части разделимы.
Отсутствие оговорки и недоступность существующего заключения дают принципиально разные результаты. Счёт после новых платежей здесь не вёлся. -/
def docketKey : String := "Первые два дела основаны на одном исходном долге 2 из договора 1 кредитору 5 на сумму 100. Событие 44 в день 2. Договор подряда в третьем деле имеет собственную историю. · Судьба требования цены и обязанности выполнить работы"

def inputs : List Input :=
  [hearing docketKey [1,1] 20 24 0,
   hearing docketKey [1,0] 20 24 0,
   hearing docketKey [1,1] 20 20 0,
   hearing docketKey [2,1] 20 24 0,
   hearing docketKey [3,1] 20 24 0,
   hearing docketKey [0,0] 20 24 0,
   hearing docketKey [0,0] 8 24 0,
   hearing docketKey [0,0] 10 24 0]

def actual (ev : Input) : Outcomes :=
  let bad := ev.history.2.getD 0 0
  let sep := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let terms := match bad with | 1 => ["работы"] | 2 => ["цена"] | 3 => ["цена","работы"] | _ => []
  let c := BookPackage.exampleCase terms (if on sep then some true else none)
  let x := {c with performance := c.performance.take 1,history := {c.history with payments := c.history.payments.take 1}}
  match x.statement ⟨cut,12⟩ ⟨seen,12⟩ with
  | .ok s =>
    let d := s.decision
    match s.credits.head?,s.duties.head? with
    | some p,some w => one [bit (d.moves "цена"),bit (d.moves "работы"),bit (d.voidFor "цена"),bit (d.voidFor "работы"),0,if p.holder==some "новый подрядчик" then p.remaining else 0,if w.mode==some .replacement then w.remaining else 0]
    | _,_ => []
  | .error .severabilityEvidence => one [0,0,0,0,1,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let bad := ev.history.2.getD 0 0
  let sep := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  if cut<10 then one [0,0,0,0,0,0,0] else if sep==1 && seen<22 then one [0,0,0,0,1,0,0] else
  let p := bit (bad==0 || (bad==1 && sep==1))
  let w := bit (bad==0 || (bad==2 && sep==1))
  one [p,w,1-p,1-w,0,p*(10000-3000),w*(10-4)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [priceN,workN,voidPrice,voidWork,gapN,cash,todo] =>
    priceN+voidPrice+gapN≤1 && workN+voidWork+gapN≤1 && cash==7000*priceN && todo==6*workN
  | _ => false

def trial : Trial := ⟨docketKey,inputs,7,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0,1,0,7000,0]],[[0,0,1,1,0,0,0]],[[0,0,0,0,1,0,0]],[[0,1,1,0,0,0,6]],[[0,0,1,1,0,0,0]],[[1,1,0,0,0,7000,6]],[[0,0,0,0,0,0,0]],[[1,1,0,0,0,7000,6]]] := by
  rw [trial.replay checked]
  rfl
end P203

end Obligations.Audit.Trial272.Succession
