import Audit.Trial272.Kernel
import Audit.BookAccordTests
import Audit.BookPaperTests
import Audit.PaymentDischargeConsistency
import Audit.Trial272.EndBook
import Obligations.AccordExamples

namespace Obligations.Audit.Trial272.ProofOfPayment
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PaymentAllocation

namespace P254
/- 6.2/1 · 312:43 · Obligations.Audit.PaymentDischargeConsistency.remainingClaim_after_credit
После зачисления требуется только остаток
Сарбаш о прекращении надлежащим исполнением, распределение по главе 2.
Две денежные обязанности 35 и 25 лица 10 перед 20. Платёж принят, модель вычисляет распределение и отдельные остаточные обязанности. 0 только первая, 1 сначала первая, 2 сначала вторая.
Поля фактов · cash:сумма;ruleN:назначение
Поля ведомости · firstN:по первой;secondN:по второй;unused:не применено;live:остаточных требований
Назначенные только на первый долг 40 оставляют 5 неприменёнными. При очередности остаток по второй продаже уже 20.
Зачисление дано банковским фактом. Очерёдность не разрешается путём введения заранее погашенной суммы. -/
def docketKey : String := "После зачисления требуется только остаток"

def inputs : List Input :=
  [hearing docketKey [35,1] 20 20 0,
   hearing docketKey [34,1] 20 20 0,
   hearing docketKey [35,2] 20 20 0,
   hearing docketKey [40,1] 20 20 0,
   hearing docketKey [40,0] 20 20 0,
   hearing docketKey [60,1] 20 20 0,
   hearing docketKey [65,1] 20 20 0,
   hearing docketKey [0,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let ruleN := ev.history.2.getD 1 0
  let o : Order := if ruleN==0 then .only .first else .firstThen (if ruleN==1 then .first else .second)
  let size : Amounts := ⟨35,25⟩
  match o.credit size cash with
  | .ok s =>
    let a := Money.remainingClaim (⟨10,20,.perform 35⟩ : Obligation Nat Nat) id ⟨35,s.shares.first⟩ rfl (.credited s.withinFirst)
    let b := Money.remainingClaim (⟨10,20,.perform 25⟩ : Obligation Nat Nat) id ⟨25,s.shares.second⟩ rfl (.credited s.withinSecond)
    let sum := fun x : Option (Obligation Nat Nat) => match x with | some ⟨10,20,.perform n⟩ => n | _ => 0
    one [sum a,sum b,s.unapplied,bit a.isSome+bit b.isSome]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let ruleN := ev.history.2.getD 1 0
  let a := if ruleN==2 then cash-25 else cash
  let b := if ruleN==0 then 0 else if ruleN==1 then cash-35 else cash
  let x := 35-a
  let y := 25-b
  one [x,y,cash-(if ruleN==0 then 35 else 60),bit (x>0)+bit (y>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cash := ev.history.2.getD 0 0
  match sheet with
  | [firstN,secondN,unused,live] =>
    firstN+secondN+cash==60+unused && live==bit (firstN>0)+bit (secondN>0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,25,0,1]],[[1,25,0,2]],[[25,0,0,1]],[[0,20,0,1]],[[0,25,5,1]],[[0,0,0,0]],[[0,0,5,0]],[[35,25,0,2]]] := by
  rw [trial.replay checked]
  rfl
end P254

namespace P255
/- 6.2/2 · 313:18 · Obligations.Audit.BookPaper.attainable
Расписка и частичное опровержение презумпции
Сарбаш о доказательстве исполнения. Интервал при частичном оспаривании из реконструкции.
Тот же станок за 120000 без соглашения о прекращении. Перечислено 30000. Оригинал на всю цену обнаружен 17. Об оспаривании последней части стало известно 25.
Поля фактов · holder:1 у должника 0 у продавца;startN:начало спорной части;cut:срез;seen:известно по
Поля ведомости · recorded:остаток реестра;minimum:нижний остаток;maximum:верхний;gapN:спорно единиц
Презумпция по документу не меняет банковский остаток 90000. До 25 оспоренная часть даёт 0…30000, после подтверждения 30000.
Оценка на конец дня без иных оснований прекращения. Достижимость каждой точки для разной опровергнутой части обоснована отдельно. -/
def docketKey : String := "Расписка и частичное опровержение презумпции"

def inputs : List Input :=
  [hearing docketKey [1,90000] 18 20 0,
   hearing docketKey [0,90000] 18 20 0,
   hearing docketKey [1,90000] 16 20 0,
   hearing docketKey [1,90000] 18 25 0,
   hearing docketKey [1,90000] 18 24 0,
   hearing docketKey [1,110000] 18 20 0,
   hearing docketKey [1,30000] 18 20 0]

def actual (ev : Input) : Outcomes :=
  let holder := ev.history.2.getD 0 0
  let startN := ev.history.2.getD 1 0
  let doc := {EndBook.custody with holder := if on holder then EndBook.sale.buyer else EndBook.sale.seller}
  let objection := {EndBook.contrary (.decided true (atDay 25)) with part := ⟨startN,120000⟩}
  match EndBook.emptyBook.assess EndBook.pay [doc] [objection] ev.cut ev.knownThrough with
  | .ok a =>
    let u := a.upper
    one [u.recordedBalance,BookPaper.residual u 0,BookPaper.residual u u.contested,u.contested]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let holder := ev.history.2.getD 0 0
  let startN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  if cut<17 || holder==0 then one [90000,90000,90000,0] else
  let n := 120000-startN
  if seen<25 then one [90000,0,n,n] else one [90000,n,n,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [recorded,minimum,maximum,gapN] =>
    minimum+gapN==maximum && maximum≤recorded && recorded+30000==120000
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[90000,0,30000,30000]],[[90000,90000,90000,0]],[[90000,90000,90000,0]],[[90000,30000,30000,0]],[[90000,0,30000,30000]],[[90000,0,10000,10000]],[[90000,0,90000,90000]]] := by
  rw [trial.replay checked]
  rfl

theorem every (a : Discharge.ProofAccount) (n : Nat) :
    (∃ r, r ≤ a.contested ∧ BookPaper.residual a r = n) ↔
      a.unexcluded ≤ n ∧ n ≤ a.recordedBalance-(a.presumedExtinguished-a.contested) :=
  BookPaper.attainable a n
end P255

namespace P256
/- 6.3/§ · 315:28 · Obligations.Audit.BookAccord.laterDate
Отступное по займу и судьба штрафа
Сарбаш об отступном. Для передачи с регистрацией реконструируется сравнение двух отметок в предмете модели.
Заём А 120000, оплачено 30000, штраф 6000, отдельный заём Б. Соглашение 12, предложение 13, период до конца 16. Условие либо по вручению, либо требуется также переход титула.
Поля фактов · deliveryN:получено;regN:регистрация;titleN:нужна регистрация;cut:срез
Поля ведомости · closed:день прекращения к срезу;principalN:заём А;pen:штраф;otherN:заём Б;due:доступно требовать по А
При двух необходимых событиях прекращение наступает по более позднему. Ожидание отступного приостанавливает требование, остаток займа и штраф ещё есть.
Моменты подтверждены в пределах согласованного периода, спор об уклонении от регистрации не исследуется. -/
def docketKey : String := "Отступное по займу и судьба штрафа"

def inputs : List Input :=
  [hearing docketKey [14,16,1] 16 30 0,
   hearing docketKey [14,16,1] 15 30 0,
   hearing docketKey [14,16,0] 15 30 0,
   hearing docketKey [14,14,1] 16 30 0,
   hearing docketKey [16,14,1] 16 30 0,
   hearing docketKey [16,14,1] 15 30 0,
   hearing docketKey [14,16,1] 11 30 0]

open Accord Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
def t (d : Nat) (h := 0) : Moment := ⟨d,h⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)

def loan : Security.Installments String String :=
  ⟨"возврат займа","заёмщик","заимодавец",1,120000,[⟨10,120000⟩],by decide,[⟨9,30000⟩]⟩
def principal : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments "заём А" "просрочка возврата" loan 11 (t 40)},true⟩
def aux : Duty String String := ⟨{schedule := {principal.case.schedule with
  ref := {principal.case.schedule.ref with duty := "начисленный штраф"},units := 6000,
  opens := t 11,due := [⟨t 11,6000⟩],paid := []}},true⟩
def other : Duty String String := ⟨{schedule := {principal.case.schedule with
  ref := {principal.case.schedule.ref with contract := "заём Б"}}},true⟩
def book : Book String String := {duties := [principal,aux,other]}
def a : Agreement String String := {
  id := "отступное за заём А",debt := principal.target,accessories := [aux.target],substitute := "передача генератора № 7",
  different := by decide,signed := t 12,period := .agreed (t 16 24),debtorAssented := yes,creditorAssented := yes,
  lawful := yes,consistentWithNature := yes}
def offer : Transfer String String := {
  fromParty := loan.debtor,toParty := loan.creditor,item := a.substitute,offered := t 13,tendered := yes,conforms := yes}

def actual (ev : Input) : Outcomes :=
  let deliveryN := ev.history.2.getD 0 0
  let regN := ev.history.2.getD 1 0
  let titleN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let c := {a with rule := if on titleN then .onRegisteredTitle else .onReceipt}
  let row := {offer with received := some (t deliveryN,yes),titleRegistered := some (t regN,yes)}
  let outcome := fun d => c.original book (some row) d (t cut 24) (t 30)
  match outcome principal.target,outcome aux.target,outcome other.target,row.completion c.rule (t 30) with
  | .ok p,.ok q,.ok r,some (u,_) => one [if p.remaining==0 then u.day else 0,p.remaining,q.remaining,r.remaining,p.demandablePastDue.certain]
  | _,_,_,_ => []

def separate (ev : Input) : Outcomes :=
  let deliveryN := ev.history.2.getD 0 0
  let regN := ev.history.2.getD 1 0
  let titleN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let dayN := if titleN==0 then deliveryN else max deliveryN regN
  if cut≥dayN then one [dayN,0,0,90000,0] else one [0,90000,6000,90000,if cut<12 then 90000 else 0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [closed,principalN,pen,otherN,due] =>
    principalN==15*pen && otherN==90000 && due≤principalN && (closed==0)==(principalN>0) && closed≤cut
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[16,0,0,90000,0]],[[0,90000,6000,90000,0]],[[14,0,0,90000,0]],[[14,0,0,90000,0]],[[16,0,0,90000,0]],[[0,90000,6000,90000,0]],[[0,90000,6000,90000,90000]]] := by
  rw [trial.replay checked]
  rfl
end P256

end Obligations.Audit.Trial272.ProofOfPayment
